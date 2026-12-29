module

public import Cerny.PhaseTests
public import Cerny.PhaseCondition

/-!
# B.2. A deterministic low-cost datum for a fixed prior

The minimizing action and column family are chosen using the full history
law. Only afterwards is a single short history z selected. This order avoids
any need to bound all the lengths in the support of the maximizing law.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

/-- B.2.72. Simultaneously control two nonnegative quantities under one law. -/
theorem select_pair {Z : Type*} [Fintype Z] (σ : FiniteLaw Z) (x y : Z → ℝ)
    {D H : ℝ} (hD : 0 < D) (hH : 0 < H)
    (hx : ∀ z, 0 ≤ x z) (hy : ∀ z, 0 ≤ y z)
    (h₁ : σ.mean x ≤ D) (h₂ : σ.mean y ≤ H) :
    ∃ z, x z ≤ 2 * D ∧ y z ≤ 2 * H := by
  obtain ⟨z, hz⟩ := σ.exists_le_mean (fun z => H * x z + D * y z)
  rw [FiniteLaw.mean_add, FiniteLaw.mul_mean, FiniteLaw.mul_mean] at hz
  have h : H * x z + D * y z ≤ 2 * D * H := by
    linarith [mul_le_mul_of_nonneg_left h₁ hH.le, mul_le_mul_of_nonneg_left h₂ hD.le]
  refine ⟨z, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hH
    linarith [mul_nonneg hD.le (hy z)]
  · apply le_of_mul_le_mul_left _ hD
    linarith [mul_nonneg hH.le (hx z)]

abbrev ShortWord (ι : Type*) (n : ℕ) := (k : Fin n) × (Fin k.val → ι)

variable {ι : Type*} {n : ℕ}

def realizedWord (p : ShortWord ι n) : List ι := List.ofFn p.2

lemma realizedWord_length (p : ShortWord ι n) : (realizedWord p).length < n := by
  simp [realizedWord]

lemma realizedWord_surj (w : List ι) (hw : w.length < n) :
    ∃ p : ShortWord ι n, realizedWord p = w :=
  ⟨⟨⟨w.length, hw⟩, w.get⟩, List.ofFn_get w⟩

def priorBudget (n r m : ℕ) (E ε u : ℝ) : ℝ :=
  2 * (n * (100 * (21 * recordBudget n m E ε u) / r))

namespace Saddle

variable {Ω R Q T I : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Nonempty R] [Fintype I] {G : TerminalGame ι Ω R Q T} {E ε : ℝ}
    (s : Saddle G I E ε) {m : ℕ}

omit [Nonempty R] in
lemma selected_affordable {i : I} (h : s.selectedCost i ≤ 21 * E ^ 2) :
    G.price (s.d i).word.length ≤ 21 * E ^ 2 := by
  unfold selectedCost at h
  linarith [le_max_right ((G.A.rank (s.d i).word : ℝ) - Fintype.card R) 0,
    sq_nonneg (G.price (s.d i).word.length)]

/-- B.2.73. Select the history only after the tests have been fixed. -/
theorem choose_history (d : Tests G.A R G.price E) {D : ℝ} (hD : 0 < D)
    (hcap : 120 * E ^ 2 ≤ (Fintype.card Q + 1 : ℝ) ^ 40)
    (h : (G.rows s.σ).law.mean
      (fun ω => recordLoss (d.encode ((G.rows s.σ).X ω))) ≤ D) :
    ∃ e : Datum G.A R G.price E G.B,
      G.prior.mean (fun ω => recordLoss (e.encode (G.X ω))) ≤ 2 * D := by
  let x (z : Transform G.A) :=
    G.prior.mean fun ω => recordLoss (d.encode (G.outputs z ω))
  have hx : s.σ.mean x ≤ D := by
    unfold TerminalGame.rows Rows.joint at h
    rw [FiniteLaw.mean_prod] at h
    exact h
  have hE : 0 < E := zero_lt_one.trans_le s.one_le
  obtain ⟨z, hz, hz'⟩ := select_pair s.σ x G.penalty hD
    (show 0 < 60 * E ^ 2 by positivity)
    (fun _ => G.prior.mean_nonneg fun _ => recordLoss_nonneg _)
    (fun _ => (historyCost_pos _ _ _).le) hx s.penalty_bound
  have hpen : G.penalty z ≤ (Fintype.card Q + 1 : ℝ) ^ 40 := by linarith
  have hlen := historyCost_cutoff G.A.card_pos s.benchmark.historyScale hpen
  obtain ⟨w, hw, hw'⟩ := z.representative
  let e : Datum G.A R G.price E G.B := ⟨d, w, by rw [hw]; exact hlen⟩
  refine ⟨e, ?_⟩
  have he (ω : Ω) : e.encode (G.X ω) = d.encode (G.outputs z ω) := by
    apply congrArg d.encode
    funext r
    exact congrFun hw' (G.X ω r)
  simp_rw [he]
  exact hz

include s in
/-- B.2.74. Terminal estimate for the given finite prior. -/
theorem datum [Fintype ι]
    (menu : Menu G.grid (Fintype.card Q) m)
    (hr : Fintype.card R ≤ Fintype.card Q) {u : ℝ} (hu₀ : 0 ≤ u) (hu : 50 * u ≤ 1 / 2)
    (hB : log (Fintype.card Q + 1 : ℝ) * (Fintype.card Q / G.B) ≤ u)
    (hg : ∀ y < Fintype.card Q, G.ShiftAffordable y u)
    (hsmall : (Fintype.card Q : ℝ) * gridSize m * (2 * ε) ≤ 1 / 2)
    (hcap : 120 * E ^ 2 ≤ (Fintype.card Q + 1 : ℝ) ^ 40) :
    ∃ e : Datum G.A R G.price E G.B,
      G.prior.mean (fun ω => recordLoss (e.encode (G.X ω))) ≤
        priorBudget (Fintype.card Q) (Fintype.card R) m E ε u := by
  have hN := G.A.card_pos
  have : Nonempty (ShortWord ι (Fintype.card Q)) := by
    obtain ⟨p, _⟩ := realizedWord_surj ([] : List ι) hN
    exact ⟨p⟩
  have hlog : 0 ≤ log (Fintype.card Q + 1 : ℝ) := log_nonneg (by simp)
  have hshort (z : ShortWord ι (Fintype.card Q)) :
      log (Fintype.card Q + 1 : ℝ) * ((realizedWord z).length / G.B) ≤ u := by
    apply le_trans _ hB
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by exact_mod_cast (realizedWord_length z).le)
        s.benchmark.historyScale.le) hlog
  obtain ⟨i, q, hi, hq, hsum, henv⟩ :=
    s.select_terminal menu realizedWord hr hu₀ hu hshort
      (fun z => hg _ (realizedWord_length z)) hsmall
  have hD : 0 < 21 * recordBudget (Fintype.card Q) m E ε u :=
    mul_pos (by norm_num) (recordBudget_pos s.tol.le hu₀)
  have henv' (y : Q) (w : List ι) (hw : w.length < Fintype.card Q) :
      (G.rows s.σ).reading G.A (s.d i).word y w ≤ q y := by
    obtain ⟨p, rfl⟩ := realizedWord_surj w hw
    exact henv y p
  obtain ⟨d, hd⟩ := (G.rows s.σ).tests_of_envelope G.A G.price E hr (s.d i).word
    (s.selected_affordable hi) q hD hq hsum henv'
  exact s.choose_history d (by positivity) hcap hd

end Saddle

end Cerny.Phase
