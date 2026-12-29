module

public import Cerny.FourLift

/-! # Ratio four (28). A protected fan avoids one prescribed extra label -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {b : Fin n → ℝ}

def Tests.hit (A : DFA ι (Fin n)) (V : Draw ι) (a D : List ι)
    (Z : Finset (Fin n)) (y x : Fin n) (t : List ι) (i : V.Ω) :=
  A.evalFrom (A.evalFrom y t) (V.word i ++ (a++D)) ∈ Z ∧
  A.evalFrom (A.evalFrom x t) (V.word i ++ (a++D)) =
    A.evalFrom (A.evalFrom y t) (V.word i ++ (a++D))

theorem Tests.avoid (ht : Tests A X U V a D Z H M)
    (hr : A.Protected R H) (hf : A.FanAt y x R (2*M+1) H)
    (h : ∀ t : List ι, t.length ≤ H → 9/10 ≤ V.law.prob (hit A V a D Z y x t)) :
    False := by
  obtain ⟨z,f,hl,hy,hx,hi⟩ := hf
  let J := Fin (2*M+1)
  let C := fun i => (univ : Finset J).filter fun j => hit A V a D Z y x (f j) i
  have hc (i) : (C i).card ≤ M := by
    let e := fun j => A.evalFrom (A.evalFrom x (f j)) (V.word i)
    have hin : Function.Injective e := fun j k he =>
      hi (hr _ (ht.room i) (hx j) (hx k) he)
    let p := A.evalFrom z (V.word i ++ (a++D))
    have hu (j) (hj : j ∈ C i) : p ∈ Z ∧ e j ∈ A.wordFibre (a++D) p := by
      have hu := (mem_filter.mp hj).2
      unfold hit at hu
      rw [hy j] at hu
      exact ⟨hu.1,A.mem_wordFibre.mpr ((A.evalFrom_of_append ..).symm.trans hu.2)⟩
    by_cases hs : (C i).Nonempty
    · obtain ⟨j,hj⟩ := hs
      rw [← card_image_of_injective _ hin]
      refine le_trans (card_le_card ?_) (ht.small p (hu j hj).1)
      intro y hy'
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hy'
      exact (hu k hk).2
    simp [not_nonempty_iff_eq_empty.mp hs]
  have he : ∑ _j : J, (9/10:ℝ) ≤ (M:ℝ) := by
    have hh : (∑ _j : J, (9/10:ℝ)) ≤
        ∑ j : J, V.law.prob (hit A V a D Z y x (f j)) :=
      sum_le_sum fun j _ => h _ (hl j)
    refine hh.trans ?_
    unfold FiniteLaw.prob
    rw [← V.law.mean_sum univ (fun j i => flag (hit A V a D Z y x (f j) i))]
    apply V.law.mean_le
    intro i
    have hs : ∑ j : J, flag (hit A V a D Z y x (f j) i) =
        ∑ _j ∈ C i, (1:ℝ) := by
      unfold C
      rw [sum_filter]
      apply sum_congr rfl
      intro j _
      by_cases h : hit A V a D Z y x (f j) i <;> simp [h]
    rw [hs,sum_const,nsmul_eq_mul,mul_one]
    exact Nat.cast_le.mpr (hc i)
  simp only [sum_const,card_univ,J,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at he
  linarith only [he,Nat.cast_nonneg (α:=ℝ) M]

end Cerny.Four
