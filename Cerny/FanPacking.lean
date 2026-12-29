module

public import Cerny.FanExact
public import Cerny.PhaseMinimax

/-!
# Case B, Part 5.1. Optimal packing and exact cover on a state set

The minimax game is finite even for an infinite alphabet. Its columns
are subsets, each accompanied by a coalescence certificate. The same
argument applies to the whole state set and to stars with arbitrary,
including empty, supports.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {σ α : Type*} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {X : Finset σ} {H L : ℕ}

/-- Primal and dual optimum data, with exact cover on X. -/
structure Packing (A : DFA α σ) (H : ℕ) (X : Finset σ) where
  value : ℝ
  row : σ → ℝ
  boxes : FiniteLaw (Boxes A H)
  support : rowSupport row ⊆ X
  feasible : Feasible A H row
  total : ∑ x, row x = value
  cover : ∀ x ∈ X, value * incidence boxes x = 1

namespace Packing

variable (p : Packing A H X)

omit [DecidableEq σ] in
theorem nonneg : 0 ≤ p.value := by
  rw [← p.total]
  exact Finset.sum_nonneg fun x _ => p.feasible.nonneg x

omit [DecidableEq σ] in
theorem bound : p.value ≤ Fintype.card σ := by
  rw [← p.total]
  simpa using p.feasible.total_le

theorem integrate {m : σ → ℝ} (hs : rowSupport m ⊆ X) :
    p.value * (p.boxes.mean fun C => ∑ x ∈ C.body, m x) = ∑ x, m x := by
  have he : (fun C : Boxes A H => ∑ x ∈ C.body, m x) =
      fun C => ∑ x, m x * flag (x ∈ C.body) := by
    funext C
    exact (sum_flag_mem _ m).symm
  rw [he]
  rw [p.boxes.mean_sum Finset.univ (fun x C => m x * flag (x ∈ C.body)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [FiniteLaw.mul_mean]
  by_cases hx : x ∈ X
  · change p.value * (m x * incidence p.boxes x) = m x
    rw [mul_left_comm, p.cover x hx, mul_one]
  · rw [support_subset_iff.mp hs x hx, zero_mul, mul_zero]

/-- B5.1.5. Duality bound at arbitrary scale, including zero. -/
theorem dominates {m : σ → ℝ} {c : ℝ}
    (hm : Feasible A H m c) (hs : rowSupport m ⊆ X) :
    (∑ x, m x) ≤ p.value * c := by
  rw [← p.integrate hs]
  exact mul_le_mul_of_nonneg_left (p.boxes.mean_le (fun C => hm.bound _ C.cell)) p.nonneg

theorem compare (p' : Packing A L X) (hl : H ≤ L) :
    p'.value ≤ p.value := by
  simpa only [p'.total, mul_one] using p.dominates (p'.feasible.mono hl) p'.support

theorem lower {R : Finset σ} (hp : A.Protected R H) (hs : R ⊆ X) :
    (R.card : ℝ) ≤ p.value := by
  simpa only [sum_setRow, mul_one] using p.dominates (protected_feasible hp)
    (by simpa using hs)

omit [DecidableEq σ] in
theorem feasible_of_minimax (d : FiniteLaw σ) {t : ℝ} (ht : 0 < t)
    (h : ∀ C : Boxes A H, d.prob (fun x => x ∈ C.body) ≤ t) :
    Feasible A H (fun x => t⁻¹ * d.wt x) := by
  refine ⟨fun x => mul_nonneg (inv_nonneg.mpr ht.le) (d.nonneg x), fun C hc => ?_⟩
  have hC := h ⟨C, hc⟩
  change (∑ x, d.wt x * flag (x ∈ C)) ≤ t at hC
  rw [sum_flag_mem] at hC
  rw [← Finset.mul_sum, inv_mul_le_iff₀ ht, mul_one]
  exact hC

omit [DecidableEq σ] in
/-- The singleton columns give a positive game value. -/
theorem positive_of_minimax (d : FiniteLaw σ) {t : ℝ}
    (h : ∀ C : Boxes A H, d.prob (fun x => x ∈ C.body) ≤ t) : 0 < t := by
  by_contra! hn
  have hz : (∑ x, d.wt x) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x _
    have hx := (h ⟨{x}, Cell.single _ _ _⟩).trans hn
    change (∑ y, d.wt y * flag (y ∈ ({x} : Finset σ))) ≤ 0 at hx
    rwa [sum_flag_mem, Finset.sum_singleton] at hx
  rw [d.sum_eq_one] at hz
  exact one_pos.not_ge hz

/-- B5.1.6. The incidence game produces both optimum data. -/
theorem exists_packing (A : DFA α σ) (H : ℕ) (X : Finset σ) :
    Nonempty (Packing A H X) := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hx
  · refine ⟨⟨0, fun _ => 0, FiniteLaw.point ⟨∅, Cell.empty A H⟩, ?_,
      ⟨fun _ => le_rfl, by simp⟩, by simp, by simp⟩⟩
    exact support_subset_iff.mpr (by simp)
  let _ : Nonempty (↥X) := hx.to_subtype
  obtain ⟨d, q, h⟩ := Phase.finite_minimax
    (fun i : ↥X => fun C : Boxes A H => flag (i.val ∈ C.body))
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image X (incidence q) hx
  let m := d.transport Subtype.val
  let t := incidence q x
  have h₀ (C : Boxes A H) : m.prob (fun y => y ∈ C.body) ≤ t := by
    unfold m FiniteLaw.prob
    rw [FiniteLaw.mean_transport]
    exact h ⟨x, hx⟩ C
  have ht := positive_of_minimax m h₀
  obtain ⟨q', he, _⟩ := thin_all q X ht hmin
  refine ⟨⟨t⁻¹, fun y => t⁻¹ * m.wt y, q', ?_, feasible_of_minimax m ht h₀, ?_, ?_⟩⟩
  · apply support_subset_iff.mpr
    intro y hy
    have hf (i : ↥X) : flag (i.val = y) = 0 :=
      flag_of_false (fun he => hy (he ▸ i.property))
    simp only [m, FiniteLaw.wt_transport, hf, FiniteLaw.mean_const, mul_zero]
  · rw [← Finset.mul_sum, m.sum_eq_one, mul_one]
  · intro y hy
    rw [he y hy, inv_mul_cancel₀ ht.ne']

end Packing

/-- Choose one optimum for each support and horizon. -/
def optimum (A : DFA α σ) (H : ℕ) (X : Finset σ) : Packing A H X :=
  Classical.choice (Packing.exists_packing A H X)

def capacity (A : DFA α σ) (H : ℕ) : ℝ :=
  (optimum A H Finset.univ).value

theorem capacity_antitone (A : DFA α σ) : Antitone (capacity A) :=
  fun _ _ h => Packing.compare _ _ h

end Cerny.Fan
