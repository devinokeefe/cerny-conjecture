module

public import Cerny.RecordsModelRoute
public import Cerny.RecordsModelCodim

/-! # Rank loss in (55) is controlled by the dispersion of W -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

theorem Frame.pushed_rank (f : Frame A Y a W L R H d C α ε)
    (hw : w.length ≤ H) :
    (finrank ℚ W : ℝ) ≤ finrank ℚ (W.map (push ℚ A w)) + 3*C*finrank ℚ W*d/n := by
  obtain ⟨I,hi,hu⟩ := remove_bad_origins Y ∅ (fun y => A.evalFrom y w)
  rw [card_empty,add_zero] at hi
  have hs : I.card ≤ 2*d := hi.trans (Nat.mul_le_mul_left 2 (f.loss w hw))
  have hker : W ⊓ LinearMap.ker (push ℚ A w) ≤ spaceOn W I := by
    intro b hb
    have hby := carrier_sub.mp f.base b hb.1
    apply mem_spaceOn.mpr
    refine ⟨hb.1,supp_sub.mpr fun x hx => ?_⟩
    by_cases hy : x ∈ Y
    · rw [← push_unique hby (hu x hy hx).1, LinearMap.mem_ker.mp hb.2]
      rfl
    · exact supp_sub.mp hby x hy
  have hnp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by simpa using A.card_pos)
  have hh : (finrank ℚ (spaceOn W I):ℝ) ≤ 3*C*finrank ℚ W*d/n := by
    rw [le_div_iff₀ hnp,mul_comm _ (n:ℝ)]
    apply (f.disperse I).trans
    have hC : 0 < C := lt_of_lt_of_le one_pos f.one
    have h' : (I.card : ℝ) + d ≤ 3*d := by
      have hl : (I.card : ℝ) ≤ 2*d := by exact_mod_cast hs
      linarith only [hl]
    calc
      _ ≤ C*finrank ℚ W * (3*d:ℝ) :=
        mul_le_mul_of_nonneg_left h' (by positivity)
      _ = _ := by ring
  conv_lhs => rw [← finrank_map_ker W (push ℚ A w), Nat.cast_add]
  exact add_le_add le_rfl ((Nat.cast_le.mpr (Submodule.finrank_mono hker)).trans hh)

def equation (A : DFA ι (Fin n)) (Z : Finset (Fin n)) (v : List ι) :
    (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun b := ∑ x ∈ Z, b (A.evalFrom x v)
  map_add' b c := by simp [sum_add_distrib]
  map_smul' c b := by simp [mul_sum]

end Cerny.Model

