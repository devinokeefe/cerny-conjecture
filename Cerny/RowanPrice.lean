module

public import Cerny.RowanInteger
public import Cerny.RowanSmall

/-!
# Rowan. Choosing the interior price after the pre-two chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.First

open Filter Real
open scoped Topology

universe u

theorem room {ξ Q : ℝ} {n : ℕ} (hn : 1 ≤ (n:ℝ))
    (hξ : 0 < ξ) (hQ : 3-ξ/2 ≤ Q) :
    (n:ℝ)^(1-Q) * (n:ℝ)^(2-10*ξ) * (n:ℝ)^(9*ξ) ≤ 1 ∧
    (n:ℝ)^(1-Q) * (n:ℝ)^(2-ξ/2) ≤ 1 := by
  have hn' := zero_lt_one.trans_le hn
  rw [← rpow_add hn', ← rpow_add hn', ← rpow_add hn']
  exact ⟨rpow_le_one_of_one_le_of_nonpos hn (by linarith),
    rpow_le_one_of_one_le_of_nonpos hn (by linarith)⟩

variable {S : Sequence.{u}} {x ξ Q : ℝ} {w : (i : ℕ) → List (S.Letter i)}
    (f : First S x ξ) (D : S.ProfileDrop)

include D

theorem choose (hξ : 0 < ξ) :
    ∃ (Q : ℝ) (w : (i : ℕ) → List (S.Letter i)), 3-ξ/2 ≤ Q ∧ S.InteriorPrice Q w ∧
      Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 D.z) ∧
      Tendsto (fun i => ((w i).length : ℝ) / (S.n i:ℝ)^Q) atTop (𝓝 0) := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_between (max_lt D.right_lt
    (show 3 - ξ/2 < 3 by linarith))
  obtain ⟨hq, hξ'⟩ := max_lt_iff.mp hQ
  obtain ⟨a, ha⟩ := S.exists_interior_price Q
  obtain ⟨hd, hl⟩ := D.last.interior_chart D.record
    (D.left_lt.trans D.ordered).le le_rfl hq hQ' ha
  exact ⟨Q, a, hξ'.le, ha, hd, hl Q hq⟩

include f

theorem setting {k K : ℕ} {τ : ℝ} (hξ : 0 < ξ) (hk : x = k*D.z)
    (hQ : 3-ξ/2 ≤ Q) (hw : S.InteriorPrice Q w)
    (hd : Tendsto (fun i => S.wordDensity i (w i)) atTop (𝓝 D.z))
    (hl : Tendsto (fun i => ((w i).length : ℝ) / (S.n i:ℝ)^Q) atTop (𝓝 0))
    (hK : 0 < K) (hK' : 1 / (K:ℝ) ≤ D.z/2/4) (hτ : 0 < τ) :
    ∀ᶠ i in atTop, Setting (S.A i) ((S.A i).fullImage (f.a i)) (f.G i) (f.B i)
      (f.d i) (f.ρ i) (f.a i) (w i) ((S.n i:ℝ)^(1-Q)) k K (D.z/2) ξ τ := by
  obtain ⟨_, _, _, _, hrec⟩ := D.record
  have hr := ratio_close f.density D.pos hk hd
  have hb := hd.eventually (lt_mem_nhds (show D.z/2 < D.z by linarith only [D.pos]))
  filter_upwards [f.ready, f.returns τ hτ, hrec, hr, hb, hl.eventually (gt_mem_nhds hτ)]
    with i hready hret hi hi' hi'' hlen
  have hn := S.real_size_pos i
  obtain ⟨h₁, h₂⟩ := room (S.real_size_one i) hξ hQ
  refine ⟨hi.1, hi.2.1, hready.1, hK, hK',
    (lt_div_iff₀ hn).mp hi'' |>.le, hi', by positivity, (hw i).loss_image,
    ?_, ?_, h₂, hready.2.2.2, hready.2.2.1, Finset.Subset.rfl, hret⟩
  · rw [cost_identity hn]
    exact mul_le_mul_of_nonneg_right hlen.le hn.le
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hready.2.1 (by positivity)) (by positivity)) h₁

end Cerny.Rowan.First
