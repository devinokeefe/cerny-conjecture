module

public import Cerny.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Case B, §§5 and 8.2. A short fan bounds a shifted kernel entry

The fan hypothesis specifies a single first endpoint and injective second
endpoints in a fixed set. Each branch uses the same root and the same budget.
-/

@[expose] public section

universe u v

namespace DFA

variable {α : Type u} {σ : Type v} (A : DFA α σ)

/-- The finite conclusion of Part 5 at one ordered pair. -/
def FanAt (x y : σ) (R : Finset σ) (s L : ℕ) : Prop :=
  ∃ z : σ, ∃ w : Fin s → List α,
    (∀ i, (w i).length ≤ L) ∧ (∀ i, A.evalFrom x (w i) = z) ∧
    (∀ i, A.evalFrom y (w i) ∈ R) ∧ Function.Injective (fun i => A.evalFrom y (w i))

end DFA

namespace Cerny

variable {α : Type u} {σ : Type v} {A : DFA α σ}

/-- B8.2.1. A row comparison for every word implies a comparison for a single entry. -/
theorem kernel_entry_of_row {x y : σ} {Z : Finset σ} (hy : y ∈ Z)
    {K : σ → σ → ℝ} {ρ : ℝ} {L : ℕ}
    (h : ∀ u : List α, u.length ≤ L →
      (∑ z ∈ Z, |K x z - K (A.evalFrom x u) (A.evalFrom z u)|) ≤ ρ)
    (u : List α) (hu : u.length ≤ L) :
    |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤ ρ :=
  (Finset.single_le_sum
    (f := fun z => |K x z - K (A.evalFrom x u) (A.evalFrom z u)|)
    (fun _ _ => abs_nonneg _) hy).trans (h u hu)

/-- B8.2.2. A nonnegative kernel of bounded second-coordinate mass is small on a fan. -/
theorem kernel_bound_of_fan {x y : σ} {R : Finset σ} {s L : ℕ}
    (hfan : A.FanAt x y R s L) (hs : 0 < s)
    {K : σ → σ → ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {κ ρ : ℝ} (hrow : ∀ z, ∑ r ∈ R, K z r ≤ κ)
    (h : ∀ u : List α, u.length ≤ L →
      |K x y - K (A.evalFrom x u) (A.evalFrom y u)| ≤ ρ) :
    K x y ≤ κ / s + ρ := by
  classical
  obtain ⟨z, w, hw, hx, hy, hinj⟩ := hfan
  let f := fun i => A.evalFrom y (w i)
  have hsub : Finset.univ.image f ⊆ R := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
    exact hy i
  have hle (i : Fin s) : K x y - ρ ≤ K z (f i) := by
    have hi := (abs_le.mp (h (w i) (hw i))).2
    rw [hx i] at hi
    unfold f
    linarith
  have hsum : (K x y - ρ) * (s : ℝ) ≤ κ := by
    calc
      _ = ∑ _i : Fin s, (K x y - ρ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i : Fin s, K z (f i) := Finset.sum_le_sum fun i _ => hle i
      _ = ∑ r ∈ Finset.univ.image f, K z r := (Finset.sum_image hinj.injOn).symm
      _ ≤ ∑ r ∈ R, K z r :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hK z i)
      _ ≤ κ := hrow z
  exact sub_le_iff_le_add.mp ((le_div_iff₀ (Nat.cast_pos.mpr hs)).mpr hsum)

/-- B8.2.3. The same bound with one additional row error applies at each shift. -/
theorem shifted_kernel_bound_of_fan {x y : σ} {R Z : Finset σ} {s L : ℕ}
    (hfan : A.FanAt x y R s L) (hs : 0 < s) (hy : y ∈ Z)
    {K : σ → σ → ℝ} (hK : ∀ a b, 0 ≤ K a b)
    {κ ρ : ℝ} (hrow : ∀ z, ∑ r ∈ R, K z r ≤ κ)
    (h : ∀ u : List α, u.length ≤ L →
      (∑ z ∈ Z, |K x z - K (A.evalFrom x u) (A.evalFrom z u)|) ≤ ρ)
    (u : List α) (hu : u.length ≤ L) :
    K (A.evalFrom x u) (A.evalFrom y u) ≤ κ / s + 2 * ρ := by
  have he := kernel_entry_of_row hy h
  have hk := kernel_bound_of_fan hfan hs hK hrow he
  linarith [(abs_le.mp (he u hu)).1]

end Cerny

