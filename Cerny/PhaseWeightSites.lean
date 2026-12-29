module

public import Cerny.PhaseWeightMean
public import Cerny.PhaseDiffusePrune

/-!
# G. One partition for all short lists

Only sites with a large probability of failure are discarded. Two
surviving sites of one class then have equal returned-mask patterns.
-/

@[expose] public section
noncomputable section

namespace Cerny.Weight

open Finset Stat Diffuse Pulse

universe u

variable {n k T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z V : Finset (Fin n)} {F G : Draw ι} {u w v B : List ι}
    {p : Fin n → ℝ} {c M E β δ b : ℝ} {x y : Fin n}
    {C : F.Ω × G.Ω → Finset (Fin n)} {cl : Fin n → Fin n}
    {L : Finset (List ι)}

theorem close_clip {K : Fin n → Fin n → ℝ} {r : Fin n → ℝ}
    (hr : ∀ z, 0 ≤ r z) (hu : ∀ z, r z ≤ 2)
    (hx : |score K r x - 1| ≤ c/4) (hy : |score K r y - 1| ≤ c/4)
    (hd : 2*rowDist K x y < c/2) : |r x - r y| < c := by
  have hh : |(∑ z, K x z * r z) - (∑ z, K y z * r z)| ≤ 2 * rowDist K x y := by
    rw [← sum_sub_distrib, rowDist, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => ?_)
    rw [← sub_mul, abs_mul, abs_of_nonneg (hr z), mul_comm]
    gcongr
    exact hu z
  rw [score, abs_le] at hx hy
  rw [abs_le] at hh
  rw [abs_lt]
  constructor <;> linarith only [hx, hy, hh, hd]

theorem discard {f : Fin n → ℝ} {m : ℝ}
    (hf : ∀ x, 0 ≤ f x) (hs : ∑ x ∈ V, f x ≤ m) (hc : 0 < c) :
    ∃ U ⊆ V, ((V \ U).card : ℝ) ≤ 16*(k+1:ℝ)/c*m ∧
      ∀ x ∈ U, 2*(k+1:ℝ) * f x ≤ c/8 := by
  let U := V.filter fun x => 2*(k+1:ℝ) * f x ≤ c/8
  refine ⟨U, filter_subset _ _, ?_, fun x hx => (mem_filter.mp hx).2⟩
  have he (x) (hx : x ∈ V \ U) : c ≤ 16*(k+1:ℝ)*f x := by
    have he : c/8 < 2*(k+1:ℝ)*f x := lt_of_not_ge fun h =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)
    linarith only [he]
  have hu := sum_le_sum he
  rw [sum_const, nsmul_eq_mul, ← mul_sum] at hu
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun x _ _ => hf x)).trans hs) (by positivity))

theorem finite_sites {K : ℕ}
    (q : Calibration A (A.fullImage B) G X Z u p k c T M E)
    (o : Output A (A.fullImage B) u Z k M F G C V cl β δ b)
    (ht : ∀ v ∈ L, IsReturn B v ∧ v.length + powerBudget n b ≤ T)
    (hd : 2*(n:ℝ)^(-δ) < c/2) (hK : 2*(K:ℝ) < (n:ℝ)^β) :
    ((sites A B X L K).card : ℝ) ≤
      (n:ℝ)^(1-δ) + 2*(16*(k+1:ℝ)/c*(M + (n:ℝ)^(1-δ) + k * ((L.card:ℝ)*E))) := by
  classical
  let f := failure A p c L u F G C
  have hf (x) : 0 ≤ f x := (F.law.prod G.law).prob_nonneg _
  have hs := (sum_le_sum_of_subset_of_nonneg (f := f) o.inside (fun x _ _ => hf x)).trans
    (total_failure q o (fun v hv => (ht v hv).2))
  obtain ⟨U,hu,hsize,hgood⟩ := discard (k := k) hf hs q.positive
  have hg : Grouped V cl (matrix A (A.fullImage B) u F G C) ⌈(n:ℝ)^β⌉₊ ((n:ℝ)^(-δ)) :=
    ⟨fun x hx => Nat.ceil_le.mpr (o.large x hx), o.diameter⟩
  obtain ⟨W,hw,hout,hbig⟩ := prune hg hu
  have he (v) (hv : v ∈ L) (x) (hx : x ∈ W) :
      |score (matrix A (A.fullImage B) u F G C) (clipped A p v) x - 1| ≤ c/4 := by
    have hi := RatioTwo.act_inside q.inside (ht v hv).1
    refine (mask_score q o (o.inside (hu (hw hx))) hv hi).trans ?_
    have hm := hgood x (hw hx)
    unfold f at hm
    linarith only [hm]
  have hsub : sites A B X L K ⊆ A.fullImage B \ W := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sites.mp hx
    refine mem_sdiff.mpr ⟨hx, fun hm => ?_⟩
    have hsmall : (W.filter fun y => cl y = cl x).card ≤ K := by
      refine (card_le_card ?_).trans hx'
      intro y hy
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨o.inside (hu (hw hy)), fun v hv => q.close_mask ?_⟩
      apply close_clip (q.clip_nonneg v) (fun _ => min_le_right _ _) (he v hv y hy) (he v hv x hm)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (o.diameter y (hu (hw hy)) x (hu (hw hm)) hy') (by norm_num)) hd
    have hle : ⌈(n:ℝ)^β⌉₊ ≤ 2*K := (hbig x hm).trans (Nat.mul_le_mul_left _ hsmall)
    exact (not_le_of_gt hK) ((Nat.le_ceil _).trans (by exact_mod_cast hle))
  have hcard : (sites A B X L K).card ≤ (A.fullImage B \ V).card + 2 * (V \ U).card := by
    refine (card_le_card hsub).trans ?_
    rw [card_sdiff_of_subset ((hw.trans hu).trans o.inside), card_sdiff_of_subset o.inside]
    rw [card_sdiff_of_subset (hw.trans hu)] at hout
    omega
  refine le_trans (b := ((A.fullImage B \ V).card : ℝ) + 2 * ((V \ U).card : ℝ))
    (by exact_mod_cast hcard) ?_
  exact add_le_add o.omit_bound (mul_le_mul_of_nonneg_left hsize (by norm_num))

end Cerny.Weight
