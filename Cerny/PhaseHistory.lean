module

public import Cerny.PhasePrior
public import Cerny.PhaseBarrier
public import Cerny.RecordsPrice

/-!
# B.2. Finite terminal prior theorem

Only two rank inequalities on the history range enter the game.
They hold for a global price minimizer and can also be supplied by
a bounded price comparison with an additional terminal barrier.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

variable {ι Q : Type*} [Fintype Q] [DecidableEq Q]

abbrev Origins (A : DFA ι Q) (w : List ι) := ↥(A.fullImage w)

abbrev Path (ι : Type*) (L : ℕ) := {v : List ι // v.length ≤ L}

def visit (A : DFA ι Q) (w : List ι) {L : ℕ} (v : Path ι L) (r : Origins A w) : Q :=
  A.evalFrom r.val v.val

def record (A : DFA ι Q) (w : List ι) (L : ℕ) (price : ℕ → ℝ) (E B : ℝ)
    (d : Datum A (Origins A w) price E B) (v : Path ι L) : Record (Fintype.card Q) :=
  d.encode (visit A w v)

/-- The price comparisons needed for the empty history test. -/
structure RankBounds (A : DFA ι Q) (w : List ι) (L : ℕ) (price : ℕ → ℝ) : Prop where
  nonneg : ∀ l, 0 ≤ price l
  rank : ∀ v : List ι, (A.rank w : ℝ) - A.rank v ≤ price v.length
  history : ∀ x v : List ι, x.length ≤ L →
    (A.rank w : ℝ) - (A.act (A.fullImage w) (x ++ v)).card ≤ price v.length + 1

/-- Exact numerical conditions at state count n. -/
structure LawBudget (n m : ℕ) (B E ε u : ℝ) : Prop where
  history_pos : 0 < B
  scale_count : 2 * (n : ℝ) ^ 4 ≤ 2 ^ m
  tol : 0 < ε
  tol_le : ε ≤ 1
  nonneg : 0 ≤ u
  small : 50 * u ≤ 1 / 2
  shift : log (n + 1 : ℝ) * (n / B) ≤ u
  retention : (n : ℝ) * gridSize m * (2 * ε) ≤ 1 / 2
  cutoff : 120 * E ^ 2 ≤ (n + 1 : ℝ) ^ 40

def Charges (n : ℕ) (price : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ y < n, ∀ l, terminalCost (price (y + l)) - terminalCost (price l) ≤
    24 * u * (1 + (price l + price l ^ 2))

variable {A : DFA ι Q} {w : List ι} {L m : ℕ} {price : ℕ → ℝ}
    {B ε u p : ℝ}

@[simp] lemma origins_card (A : DFA ι Q) (w : List ι) :
    Fintype.card (Origins A w) = A.rank w := Fintype.card_coe _

lemma origin_image (v : Path ι L) (z : List ι) :
    univ.image ((fun q => A.evalFrom q z) ∘ visit A w v) =
      A.act (A.fullImage w) (v.val ++ z) := by
  ext y
  simp only [mem_image, mem_univ, true_and, Function.comp_apply,
    visit, DFA.mem_act, DFA.evalFrom_of_append]
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r.val, r.property, hr⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨⟨q, hq⟩, h⟩

/-- B.2.75. The finite prior-dependent terminal estimate. Repeated histories
in any finite prior are allowed. Only the two rank comparisons and the
displayed price and scale conditions are needed. -/
theorem terminal_prior [Fintype ι] (hr : RankBounds A w L price)
    (hb : LawBudget (Fintype.card Q) m B (1 + price w.length) ε u)
    (hg : Charges (Fintype.card Q) price u) :
    PriorEstimate (record A w L price (1 + price w.length) B)
      (priorBudget (Fintype.card Q) (A.rank w) m (1 + price w.length) ε u) := by
  classical
  intro X inst ne path
  have : Nonempty (Origins A w) := (A.fullImage_nonempty w).to_subtype
  let μ := FiniteLaw.uniformOn (univ : Finset X) univ_nonempty
  let G : TerminalGame ι X (Origins A w) Q (MenuIndex m) :=
    ⟨A, μ, fun i => visit A w (path i), dyadicGrid _ m A.card_pos, price, B⟩
  have hbench : G.Benchmark := by
    refine ⟨hr.nonneg, hb.history_pos, ?_, ?_⟩
    · intro v
      rw [origins_card]
      exact hr.rank v
    · intro i v
      change (Fintype.card (Origins A w) : ℝ) -
        (univ.image ((fun q => A.evalFrom q v) ∘ visit A w (path i))).card ≤ price v.length + 1
      rw [origins_card, origin_image]
      exact hr.history _ _ (path i).property
  have hw : G.A.rank w = Fintype.card (Origins A w) := (origins_card A w).symm
  obtain ⟨V, hlo, hhi, σ, S, ν, hmin, hmax⟩ := G.saddle hbench hw hb.tol
  have hE : 1 ≤ 1 + price w.length := le_add_of_nonneg_right (hr.nonneg _)
  let s : Saddle G S (1 + price w.length) ε :=
    ⟨σ, ν, Subtype.val, V, hbench, hE, hb.tol, hb.tol_le, hlo, hhi, hmin, hmax⟩
  have hsize : Fintype.card (Origins A w) ≤ Fintype.card Q :=
    (origins_card A w).trans_le (A.rank_le_card w)
  obtain ⟨d, hd⟩ := s.datum (dyadicMenu _ _ A.card_pos hb.scale_count) hsize
    hb.nonneg hb.small hb.shift hg hb.retention hb.cutoff
  refine ⟨d, ?_⟩
  change μ.mean (fun i => recordLoss (record A w L price (1 + price w.length) B d (path i))) ≤
    priorBudget (Fintype.card Q) (Fintype.card (Origins A w)) m (1 + price w.length) ε u at hd
  have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [origins_card] at hd
  unfold μ at hd
  rw [FiniteLaw.mean_uniformOn, card_univ, inv_mul_le_iff₀ hp] at hd
  exact hd

/-- B.2.76. A global price minimizer supplies the two comparisons. -/
theorem price_rank_bounds (hw : A.PriceMinimizer p w) (hp : 0 ≤ p) (hL : p * L ≤ 1) :
    RankBounds A w L (fun l => p * l) := by
  refine ⟨fun _ => mul_nonneg hp (Nat.cast_nonneg _), hw.loss_rank hp, ?_⟩
  intro x v hx
  have h := hw.loss_image (x ++ v)
  rw [List.length_append, Nat.cast_add, mul_add] at h
  have hx' : p * x.length ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hx) hp).trans hL
  change ((A.fullImage w).card : ℝ) - _ ≤ p * v.length + 1
  linarith

lemma charges_linear {n : ℕ} (hp : 0 ≤ p) (hu : u ≤ 1) (hs : p * n ≤ u) :
    Charges n (fun l => p * l) u := by
  intro y hy l
  have hy' : p * y ≤ u :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hy.le) hp).trans hs
  have hδ := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) y)
  have hh := mul_nonneg hp (Nat.cast_nonneg (α := ℝ) l)
  dsimp only
  rw [Nat.cast_add, mul_add, add_comm (p * y)]
  apply (terminalCost_shift hδ (hy'.trans hu)).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hy' (by norm_num))
    (add_le_add le_rfl (le_add_of_nonneg_right (sq_nonneg _)))
    (by positivity) (mul_nonneg (by norm_num) (hδ.trans hy'))

/-- B.2.77. The prior theorem with direct linear-price hypotheses. -/
theorem priced_prior [Fintype ι] (hw : A.PriceMinimizer p w) (hp : 0 ≤ p) (hL : p * L ≤ 1)
    (hb : LawBudget (Fintype.card Q) m B (1 + p * w.length) ε u)
    (hg : p * Fintype.card Q ≤ u) :
    PriorEstimate (record A w L (fun l => p * l) (1 + p * w.length) B)
      (priorBudget (Fintype.card Q) (A.rank w) m (1 + p * w.length) ε u) :=
  terminal_prior (price_rank_bounds hw hp hL) hb (charges_linear hp (by linarith [hb.small]) hg)


/-- B.2.78. A bounded comparison window suffices with the extra barrier.
The second loss bound is needed only through K+D+L. -/
theorem local_rank_bounds {c K D : ℝ} (hp : 0 ≤ p) (hL : p * L ≤ 1)
    (hc : log (Fintype.card Q + 1 : ℝ) ≤ c) (hD : 0 < D)
    (h₁ : ∀ v : List ι, (v.length : ℝ) ≤ K + D →
      (A.rank w : ℝ) - A.rank v ≤ p * v.length)
    (h₂ : ∀ v : List ι, (v.length : ℝ) ≤ K + D + L →
      (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p * v.length) :
    RankBounds A w L (localPrice p c K D) := by
  have hr : (A.rank w : ℝ) ≤ Fintype.card Q := by exact_mod_cast A.rank_le_card w
  refine ⟨localPrice_nonneg hp, ?_, ?_⟩
  · intro v
    rcases le_total (v.length : ℝ) (K + D) with h | h
    · exact (h₁ v h).trans (localPrice_floor _)
    · exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hr.trans (localPrice_long hp hc hD h))
  · intro x v hx
    rcases le_total (v.length : ℝ) (K + D) with h | h
    · have hx' : (x.length : ℝ) ≤ L := by exact_mod_cast hx
      have hv : ((x ++ v).length : ℝ) ≤ K + D + L := by
        rw [List.length_append, Nat.cast_add]
        linarith
      have hcost := h₂ _ hv
      rw [List.length_append, Nat.cast_add, mul_add] at hcost
      linarith [mul_le_mul_of_nonneg_left hx' hp,
        localPrice_floor (p := p) (c := c) (K := K) (D := D) v.length]
    · exact (sub_le_self _ (Nat.cast_nonneg _)).trans
        ((hr.trans (localPrice_long hp hc hD h)).trans (le_add_of_nonneg_right zero_le_one))

theorem charges_local {n : ℕ} {c K D : ℝ}
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hD : 0 < D) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hy : p * n ≤ u / 3) (hg : 2 * (c * (n / D)) ≤ u / 3) :
    Charges n (localPrice p c K D) u := by
  intro y hy' l
  have h : (y : ℝ) ≤ n := by exact_mod_cast hy'.le
  have hh := (mul_le_mul_of_nonneg_left h hp).trans hy
  have hg' : 2 * (c * (y / D)) ≤ u / 3 := by
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h hD.le) hc) (by norm_num : (0 : ℝ) ≤ 2)).trans hg
  exact relative_terminal_shift (localPrice_nonneg hp _) (localPrice_nonneg hp _) hu hu'
    (localPrice_step hp hc hD hu hu' hh hg' l)

/-- B.2.79. The local datum stays below the point where comparisons end. -/
theorem local_terminal_length {c K D E : ℝ} {R : Type*} [Fintype R]
    (d : Datum A R (localPrice p c K D) E B)
    (hp : 0 ≤ p) (hc : log (Fintype.card Q + 1 : ℝ) ≤ c) (hD : 0 < D)
    (hsmall : 21 * E ^ 2 < Fintype.card Q) :
    (d.terminal.length : ℝ) < K + D := by
  by_contra! h
  exact hsmall.not_ge ((localPrice_long hp hc hD h).trans d.affordable)

end Cerny.Phase
