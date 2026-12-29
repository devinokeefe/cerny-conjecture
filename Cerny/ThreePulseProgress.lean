module

public import Cerny.ThreePulseRepeat

/-! # First tree. Sequential growth with a positive initial fraction -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Filter Pulse Stat Finset
open scoped Classical

universe u

variable {S : Sequence.{u}} {n H d k : ℕ} {ι : Type u}
    {A : DFA ι (Fin n)} {m : Code ι} {X Y Z I : Finset (Fin n)}
    {b v w u q : List ι} {x y : Fin n} {L : Finset (List ι)}

open Pulse.Sequential Real

variable {D T B J K : ℕ} {R Q : Draw ι} {M : Finset (List ι)} {F : Finset (Fin n)}
    {c δ r : ℝ}

theorem progress : Progress.{u} := by
  intro n J K B D T ι A b m L Q R c δ hn hj hc hδ he hb hQ hR hd hm hL hs
  let Y := A.fullImage b
  obtain ⟨q,hq,F,_,hF,hinj,hf⟩ := fixed_prefix A Y Q hδ hQ hd
  let r := 16 * log n / (c*J)
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hj' : 0 < (J:ℝ) := Nat.cast_pos.mpr hj
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (log_nonneg hn'.le))
    (by positivity)
  let f := m.colour A Y L
  let d := distance m A Y L R b q
  have hnear : ∃ x, K ≤ 8*(near Y F d r x).card := by
    by_contra! hno
    obtain ⟨M,_,_,Z,_,_,hpay⟩ := repeated_choice hm hr hq hR hb hd hL hs hF he hno J le_rfl
    have hu := (le_add_of_nonneg_left (volume_nonneg Z (m.colour A Y M))).trans hpay
    have hpos : 0 < (A.rank b:ℝ) := Nat.cast_pos.mpr (A.rank_pos b)
    have hle : (A.rank b:ℝ) ≤ n := Nat.cast_le.mpr
      ((A.rank_le_card b).trans_eq (Fintype.card_fin _))
    have ht : (J:ℝ)*(c*n*r/4) = 4*n*log n := by
      unfold r
      field_simp
      ring
    have hlog : (A.rank b:ℝ)*log (A.rank b) ≤ n*log n :=
      mul_le_mul hle (log_le_log hpos hle) (log_nonneg
        (by exact_mod_cast (show 1 ≤ A.rank b from A.rank_pos b))) (Nat.cast_nonneg _)
    linarith only [hu, ht, hlog, mul_pos (zero_lt_one.trans hn') (log_pos hn')]
  obtain ⟨x,hx⟩ := hnear
  let U := near Y F d r x
  have hsub : U ⊆ F := (filter_subset _ _).trans inter_subset_right
  refine ⟨A.act U q,?_,?_,?_⟩
  · rw [(A.card_act_eq_iff U q).mpr (hinj.mono hsub),div_le_iff₀ (by norm_num : (0:ℝ)<8),mul_comm]
    exact_mod_cast hx
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := A.mem_act.mp hy
    exact hf z (hsub hz)
  intro y hy z hz
  obtain ⟨i,hi,rfl⟩ := A.mem_act.mp hy
  obtain ⟨j,hj,rfl⟩ := A.mem_act.mp hz
  have hsymm (p q : Fin n) :
      Marker.dist A f R b p q = Marker.dist A f R b q p := by
    unfold Marker.dist
    congr 1
    funext k
    exact propext ne_comm
  change Marker.dist A f R b _ _ ≤ _
  refine (Marker.dist_triangle _ _ _ _ _ _ (A.evalFrom x q)).trans ?_
  rw [hsymm (A.evalFrom i q),hsymm (A.evalFrom j q)]
  exact (add_le_add (mem_filter.mp hi).2 (mem_filter.mp hj).2).trans_eq
    (by unfold r; ring)

end Cerny.Triple
