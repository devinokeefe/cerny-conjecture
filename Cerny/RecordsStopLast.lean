module

public import Cerny.RecordsStopLimit

/-!
# Common selector. Applying one pair law on the last open plateau
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter

theorem selector_of_pair {S : Sequence.{u}} (D : S.ProfileDrop)
    (hpair : ∀ β : ℝ, 0 < β → ∃ ξ : ℝ, 0 < ξ ∧ AccessPair.{u} (D.z/2) β ξ) :
    Nonempty (Selector S D.z) := by
  obtain ⟨_,β,_,hβ,he⟩ := D.record
  obtain ⟨ξ,hξ,hF⟩ := hpair β hβ
  obtain ⟨θ,hθ,hθ'⟩ := exists_between
    (lt_min (by norm_num : (0:ℝ) < 1/100) (lt_min (by positivity : (0:ℝ) < ξ/8)
      (by linarith only [D.right_lt] : (0:ℝ) < (3-D.q)/4)))
  have ht := lt_min_iff.mp hθ'
  have hh := lt_min_iff.mp ht.2
  have hz := eventually_selectorScale (half_pos D.pos) hθ ht.1.le
    (by linarith only [hh.1] : 8*θ ≤ ξ)
  obtain ⟨b,hb⟩ := S.exists_interior_price (3-θ)
  obtain ⟨hd,hw⟩ := D.last.interior_chart D.record
    (D.left_lt.trans D.ordered).le le_rfl
    (by linarith only [hh.2,hθ]) (by linarith only [hθ]) hb
  apply selector_of_eventually hd hθ hβ
  filter_upwards [he,S.grows.eventually hF,S.grows.eventually hz,
    hd.eventually (lt_mem_nhds (half_lt_self D.pos)),
    (hw (3-4*θ) (by linarith only [hh.2])).eventually
      (gt_mem_nhds zero_lt_one)] with i hi hf z hden hlen
  let _ := S.finite i
  have hprice := hb i
  rw [show 1-(3-θ) = -2+θ by ring] at hprice
  have hd' : D.z/2 * S.n i ≤ (S.A i).rank (b i) :=
    ((lt_div_iff₀ z.np).mp hden).le
  have hl : ((b i).length : ℝ) ≤ (S.n i:ℝ)^(3-4*θ) := by
    have hn := z.np
    simpa only [one_mul] using (div_lt_iff₀ (by positivity :
      0 < (S.n i:ℝ)^(3-4*θ))).mp hlen |>.le
  obtain ⟨F,htime,hsparse⟩ := hf (S.Letter i) (S.A i) ((S.A i).fullImage (b i))
    hi.1 hi.2.1 hi.2.2.1 hd' (fun v => (hprice.loss_image v).trans
      (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le z.n1 (by linarith only [hh.1,hθ]))
        (Nat.cast_nonneg _)))
  have hn := z.np
  exact z.selector hi.1 hi.2.1 hi.2.2.1
    ((Nat.floor_le (by positivity)).trans_lt (half_lt_self (by positivity)))
    hd' hprice hl htime hsparse

end Cerny.Rowan
