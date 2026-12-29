module

public import Cerny.PhaseSupport
public import Cerny.PhaseTelescoping
public import Cerny.PhaseGrid

/-!
# B.2. Selecting scales and assembling the translated estimate

The base loss and the tangent scale both refer to the original history
law. They are the same for every translated history. A different auxiliary
vector at each regularization scale is allowed.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

def gridSize (m : ℕ) : ℝ := (m + 1 : ℝ) ^ 2

lemma gridSize_pos (m : ℕ) : 0 < gridSize m := by unfold gridSize; positivity

def translatedBudget (m : ℕ) (E ε u : ℝ) : ℝ :=
  gridSize m * (2 * ε + 6144 * u * E ^ 2)

def recordBudget (n m : ℕ) (E ε u : ℝ) : ℝ :=
  2 * (1 + 4 * n * translatedBudget m E ε u +
    m * (4 * (3904 * E ^ 2) + 196 * (n + 1 : ℝ) * translatedBudget m E ε u))

lemma Menu.t_nonneg {T : Type*} [Fintype T] {D : Grid T} {n m : ℕ}
    (menu : Menu D n m) (k : ℕ) : 0 ≤ menu.t k := by
  obtain ⟨_, _, _, h⟩ := menu.cover 0 le_rfl (sq_nonneg _)
  obtain ⟨x, hx, _⟩ := h k
  exact hx ▸ D.t_nonneg x

namespace Saddle

variable {ι Ω R Q T I Z : Type*} [Fintype Ω] [Fintype T] [Fintype Q] [DecidableEq Q]
    [Fintype R] [Fintype I] {G : TerminalGame ι Ω R Q T} {E ε : ℝ}
    (s : Saddle G I E ε) {m : ℕ}

abbrev Active (m : ℕ) := s.Columns (s.retained (gridSize m))

def test (c : s.Active m) : Q → ℝ := s.column c.1.val c.2.val

def shifted (g : List ι) : Rows (Transform G.A × Ω) R Q :=
  (G.rows s.σ).push (G.eval g)

/-- B.2.53. A single tangent scale for each active column. -/
theorem scale_cover [Nonempty R] (menu : Menu G.grid (Fintype.card Q) m)
    (hr : Fintype.card R ≤ Fintype.card Q) (c : s.Active m) :
    ∃ δ : ℝ, 32 * (s.base c.1.val c.2.val + 1 / Fintype.card Q) ≤ δ ∧
      δ ≤ 64 * (s.base c.1.val c.2.val + 1 / Fintype.card Q) ∧
      ∀ k, ∃ x, G.grid.t x = menu.t k ∧ G.grid.δ x = δ := by
  apply menu.cover _ (s.base_nonneg _ _)
  have h : s.base c.1.val c.2.val ≤ (Fintype.card R : ℝ) ^ 2 :=
    (G.rows s.σ).C_le_sq_card (abs_cell _ _)
  exact h.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hr) 2)

theorem total_delta [Nonempty R] {δ : s.Active m → ℝ}
    (hδ : ∀ c, δ c ≤ 64 * (s.base c.1.val c.2.val + 1 / Fintype.card Q)) :
    ∑ c, s.weight c * δ c ≤ 3904 * E ^ 2 := by
  have hN : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr G.A.card_pos
  have hsum : (∑ c : s.Active m, s.weight c) * (1 / Fintype.card Q : ℝ) ≤ 1 := by
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hN, one_mul]
    exact s.weight_card _
  calc
    _ ≤ ∑ c : s.Active m,
        64 * (s.weight c * s.base c.1.val c.2.val + s.weight c * (1 / Fintype.card Q)) := by
      apply sum_le_sum
      intro c _
      rw [← mul_add, mul_left_comm (64 : ℝ)]
      exact mul_le_mul_of_nonneg_left (hδ c) (s.weight_nonneg c)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_mul]
      have hE : 1 ≤ E ^ 2 := one_le_pow₀ s.one_le
      linarith [s.base_sum (s.retained (gridSize m))]

/-- B.2.54. The selected auxiliary tangent stays in the required interval
by the unshifted near-optimality of each retained component. -/
theorem slope_small (menu : Menu G.grid (Fintype.card Q) m) (c : s.Active m)
    (x : T) (hlarge : 32 * (s.base c.1.val c.2.val + 1 / Fintype.card Q) ≤ G.grid.δ x) :
    (s.d c.1.val).aux.u c.2.val x ≤ 1 / 2 := by
  have h := (s.shifted []).trialGap_valid G.grid (G.eval (s.d c.1.val).word)
    (s.d c.1.val).aux c.2.val x
  apply h.slope_control (G.grid.t_nonneg x) (G.grid.δ_pos x)
  have hgap := s.retained_cell_gap (gridSize_pos m).le menu.weight c x
  have he : (s.shifted []).C (s.column c.1.val c.2.val) (s.column c.1.val c.2.val) =
      s.base c.1.val c.2.val := rfl
  apply le_trans _ hlarge
  exact mul_le_mul_of_nonneg_left (add_le_add he.le hgap) (by norm_num)

variable [Nonempty R]

/-- B.2.55. Build a regularization scale from the actual saddle choices.
Λ already includes the cost of selecting a scale. -/
theorem make_scale (menu : Menu G.grid (Fintype.card Q) m) (g : Z → List ι)
    {u : ℝ} (hu : 50 * u ≤ 1 / 2)
    (hB : ∀ z, log (Fintype.card Q + 1 : ℝ) * ((g z).length / G.B) ≤ u)
    (hg : ∀ z, G.ShiftAffordable (g z).length u)
    (δ : s.Active m → ℝ)
    (hδ : ∀ c, 32 * (s.base c.1.val c.2.val + 1 / Fintype.card Q) ≤ δ c)
    (k : ℕ) (pick : s.Active m → T) (hpick : ∀ c, G.grid.t (pick c) = menu.t k ∧
      G.grid.δ (pick c) = δ c) :
    ∃ A : Rows.Scale (fun z => s.shifted (g z)) (fun c : s.Active m => s.weight c)
        δ s.test (translatedBudget m E ε u), A.t = menu.t k := by
  let a (c : s.Active m) := (s.d c.1.val).aux.a c.2.val (pick c)
  let v (c : s.Active m) := (s.d c.1.val).aux.u c.2.val (pick c)
  let gap (z : Z) (c : s.Active m) := s.cellGap (g z) c.1.val c.2.val (pick c)
  refine ⟨⟨menu.t k, a, v, gap, menu.t_nonneg k, ?_, ?_, ?_, ?_⟩, rfl⟩
  · exact fun c => (s.d c.1.val).aux.nonneg _ _
  · intro c
    exact s.slope_small menu c (pick c) ((hδ c).trans_eq (hpick c).2.symm)
  · intro z c
    rw [← (hpick c).1, ← (hpick c).2]
    exact (s.shifted (g z)).trialGap_valid G.grid (G.eval (s.d c.1.val).word)
      (s.d c.1.val).aux c.2.val (pick c)
  · intro z
    exact (s.selected_gap _ (gridSize_pos m).le menu.weight (g z) pick).trans
      (mul_le_mul_of_nonneg_left (s.shift_bound (g z) hu (hB z) (hg z)) (gridSize_pos m).le)

/-- B.2.56. Each retained output may choose its own translation. The
minimizing and history laws remain the original ones throughout. -/
theorem translated_bound [Fintype Z] [Nonempty Z]
    (menu : Menu G.grid (Fintype.card Q) m) (g : Z → List ι)
    (hr : Fintype.card R ≤ Fintype.card Q) {u : ℝ} (hu₀ : 0 ≤ u) (hu : 50 * u ≤ 1 / 2)
    (hB : ∀ z, log (Fintype.card Q + 1 : ℝ) * ((g z).length / G.B) ≤ u)
    (hg : ∀ z, G.ShiftAffordable (g z).length u)
    (pick : s.Active m → Z) :
    ∑ c : s.Active m, s.weight c * (s.shifted (g (pick c))).C (s.test c) (s.test c) ≤
      recordBudget (Fintype.card Q) m E ε u := by
  choose δ hδ hδ' hx using s.scale_cover menu hr
  have ex (k : ℕ) :
      ∃ A : Rows.Scale (fun z => s.shifted (g z)) (fun c : s.Active m => s.weight c)
          δ s.test (translatedBudget m E ε u), A.t = menu.t k := by
    choose f hf using fun c => hx c k
    exact s.make_scale menu g hu hB hg δ hδ k f hf
  choose A hA using ex
  have hstep (i : ℕ) (hi : i < m) : (A (i+1)).t = 2 * (A i).t := by
    rw [hA, hA, menu.step i hi]
  have hr' : (Fintype.card R : ℝ) ≤ Fintype.card Q := by exact_mod_cast hr
  have hmax : 2 * (Fintype.card R : ℝ) ≤ (A m).t := by
    rw [hA]
    exact (mul_le_mul_of_nonneg_left hr' (by norm_num)).trans menu.last
  have hN : 0 < (Fintype.card Q : ℝ) := Nat.cast_pos.mpr G.A.card_pos
  have hpos (c : s.Active m) : 0 < δ c := by
    have h₀ := s.base_nonneg c.1.val c.2.val
    exact lt_of_lt_of_le (by positivity) (hδ c)
  have hΛ : 0 ≤ translatedBudget m E ε u := by
    unfold translatedBudget
    have h₀ := s.tol
    exact mul_nonneg (gridSize_pos _).le (by positivity)
  have hfirst : (∑ c : s.Active m, s.weight c) * ((A 0).t * Fintype.card R) ≤ 1 := by
    rw [hA, menu.first]
    have h₀ : 1 ≤ (Fintype.card Q : ℝ) := by
      exact_mod_cast (show 1 ≤ Fintype.card Q from G.A.card_pos)
    calc
      _ ≤ (Fintype.card Q : ℝ) * (1 / (Fintype.card Q : ℝ) ^ 3 * Fintype.card Q) :=
        mul_le_mul (s.weight_card _) (mul_le_mul_of_nonneg_left hr' (by positivity))
          (by positivity) hN.le
      _ ≤ _ := by field_simp; linarith
  have hs := Rows.translated_squares A m hstep hmax s.weight_nonneg
    (fun _ => abs_cell _ _) hpos hΛ pick
  apply hs.trans
  unfold recordBudget
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact add_le_add (add_le_add hfirst le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (s.total_delta hδ') (by norm_num)) le_rfl) (Nat.cast_nonneg _))

end Saddle

end Cerny.Phase
