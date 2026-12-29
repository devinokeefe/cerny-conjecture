module

public import Cerny.PulseGate

/-!
# G. Closing the list argument by a single choice of exponents

The time inequalities hold at every fixed interior point, so we can
choose one sufficiently close to two. No limiting value of α at two
and no continuity hypothesis on α enter the proof.
-/

@[expose] public section

namespace Cerny.Pulse

universe u

variable {S : Sequence.{u}} (P : CaseASequence S)

theorem no_amplifies {β : ℝ} (hb : 0 < β) : ¬ Amplifies P β := by
  intro amp
  obtain ⟨e,he,hu⟩ := exists_between (lt_min (show 0 < β/6 by positivity)
    (lt_min (show 0 < P.ρ/4 from div_pos P.routed.positive (by norm_num))
      (show 0 < (P.D.p-2)/4 from div_pos (sub_pos.mpr P.D.left_lt) (by norm_num))))
  obtain ⟨he₁,ht⟩ := lt_min_iff.mp hu
  obtain ⟨he₂,he₃⟩ := lt_min_iff.mp ht
  let h := 2 + e
  let a := P.α h
  have hh : 2 < h := by unfold h; linarith only [he]
  have hp : h < P.D.p := by unfold h; linarith only [he, he₃]
  obtain ⟨hl,_,hr⟩ := P.times.time h h hh le_rfl hp
  have heq : h = 2+e := rfl
  have hlo : 0 < a - 5*e := by unfold a; linarith only [hr, heq, he₂]
  have hhi : a + e < 1 := by unfold a; linarith only [hl, heq, he₃, he]
  obtain ⟨ℓ,hℓ,hℓ'⟩ := exists_between (max_lt P.D.right_lt
    (show 3-e < 3 by linarith only [he]))
  obtain ⟨hq,hℓ₀⟩ := max_lt_iff.mp hℓ
  exact no_lists P hh hp (show P.α h < a+e from lt_add_of_pos_right a he)
    hhi (show h+1-P.α h < h+1-a+e from lt_add_of_pos_right _ he)
    (amp (a-5*e) (h+1-a+e) (h+1-a+2*e) ℓ (a+e) hlo
      (by linarith only [he,hhi])
      (lt_of_le_of_lt hl (lt_add_of_pos_right _ he)) (by linarith only [he])
      hq hℓ' (by linarith only [heq,he,hℓ₀]) (by linarith only [he,hlo])
      hhi (by linarith only [he₁]))

end Cerny.Pulse
