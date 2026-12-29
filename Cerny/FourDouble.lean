module

public import Cerny.FourPrimitive
public import Cerny.FourLift

/-!
# Separation (28)–(29). Rooted readings in rational rows

After a double, the reading at its transported output is either
unchanged or zero, according as the fibre is unchanged or grows.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Diffuse
open scoped Classical

variable {n H s : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {D v w : List ι} {Y : Finset (Fin n)}
    {x y : Fin n}

theorem push_cell {b : Fin n → R} (h : supp b ⊆ Y) (w : List ι) (y : Fin n) :
    push R A w b y = ∑ i ∈ cell A Y w y, b i := by
  rw [push_apply,cell,sum_filter]
  symm
  apply sum_subset (subset_univ _)
  intro i _ hi
  rw [supp_sub.mp h i hi,ite_self]

theorem Primitive.at_prefix {W U : Submodule R (Fin n → R)} {b : Fin n → R}
    (hb : Primitive W U s b) (hw : Primitive W U s (push R A (w++v) b))
    (hx : b x ≠ 0) : push R A w b (A.evalFrom x w) = b x := by
  apply push_unique Subset.rfl
  intro y hy he
  apply hb.inj hw hy (mem_supp.mpr hx)
  simp only [DFA.evalFrom_of_append,he]

theorem Cancels.rat (z : Cancels A Y D H)
    {b : Fin n → ℚ} (hb : b ∈ null ℚ A Y D)
    (hw : w.length ≤ 2*H) (hc : 3 ≤ (cell A Y w y).card) :
    push ℚ A w b y = 0 := by
  rw [push_cell (mem_null.mp hb).2]
  exact_mod_cast z _ (map_rat hb) w hw y hc

theorem Cancels.double (z : Cancels A Y D H)
    {b : Fin n → ℚ} (hb : b ∈ null ℚ A Y D)
    (hw : (w++v).length ≤ 2*H) (hc : (cell A Y w y).card = 2) :
    push ℚ A (w++v) b (A.evalFrom y v) =
      if cell A Y (w++v) (A.evalFrom y v) = cell A Y w y then push ℚ A w b y else 0 := by
  split
  · rename_i he
    rw [push_cell (mem_null.mp hb).2,push_cell (mem_null.mp hb).2,he]
  · rename_i hn
    apply z.rat hb hw
    have hs : cell A Y w y ⊆ cell A Y (w++v) (A.evalFrom y v) := by
      intro i hi
      obtain ⟨hy,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hy,by rw [DFA.evalFrom_of_append,he]⟩
    have := card_lt_card (show cell A Y w y ⊂ cell A Y (w++v) (A.evalFrom y v) from
      ⟨hs,fun h => hn (Subset.antisymm h hs)⟩)
    omega

end Cerny.Four
