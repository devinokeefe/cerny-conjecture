module

public import Cerny.FourRank

/-! # Common linear model (56). Transport of the support bound -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Finset Four Module

theorem dense_push {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {w : List ι} {S : Finset (Fin n)}
    {U : Submodule ℚ (Fin n → ℚ)} {c : ℝ}
    (hs : carrier U ⊆ S)
    (hi : Set.InjOn (fun x => A.evalFrom x w) ↑S)
    (hc : 0 ≤ c)
    (hd : ∀ T : Finset (Fin n), (finrank ℚ (spaceOn U T):ℝ) ≤ c*T.card)
    (T : Finset (Fin n)) :
    (finrank ℚ (spaceOn (U.map (push ℚ A w)) T):ℝ) ≤ c*T.card := by
  classical
  let R := S.filter fun x => A.evalFrom x w ∈ T
  have hcard : R.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => A.evalFrom x w)
    · exact fun _ hx => (mem_filter.mp hx).2
    · exact fun _ hx _ hy => hi (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hle : spaceOn (U.map (push ℚ A w)) T ≤ (spaceOn U R).map (push ℚ A w) := by
    intro b hb
    obtain ⟨⟨a,ha,rfl⟩,ht⟩ := mem_spaceOn.mp hb
    refine ⟨a, mem_spaceOn.mpr ⟨ha,?_⟩, rfl⟩
    intro x hx
    have hs' := carrier_sub.mp hs a ha
    have hx' := hs' hx
    refine mem_filter.mpr ⟨hx', ht (mem_supp.mpr ?_)⟩
    have hu : UniqueOrigin S (fun y => A.evalFrom y w) x :=
      fun y hy he => hi hy hx' he
    rw [push_unique hs' hu]
    exact mem_supp.mp hx
  have hr := finrank_map_ker (spaceOn U R) (push ℚ A w)
  have hdim := (Submodule.finrank_mono hle).trans ((Nat.le_add_right _ _).trans_eq hr)
  exact (Nat.cast_le.mpr hdim).trans ((hd R).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) hc))

end Cerny.Model
