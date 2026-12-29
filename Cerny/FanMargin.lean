module

public import Cerny.FanCover

/-!
# Case B, Parts 5.6 and 5.7. The packet contradiction

Each of large cells, missed cells and unsafe mass consumes at most
one quarter of the later packing value. The estimates apply at a
single scale and require no limit passage.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

/-- Numerical margins for the final covering argument. -/
structure CoverMargin (n d k : ℕ) (p q δ : ℝ) : Prop where
  positive : 0 < q
  cutoff : 0 < k
  accuracy : 0 < δ
  upper : δ ≤ 1
  order : q ≤ p
  density : 4 * (n : ℝ) ≤ k * q
  tree : 4 * (n : ℝ) * (((d + 1 : ℕ) : ℝ) ^ (k + 1) * δ) ≤ q
  loss : 4 * ((1 + 2 * (d : ℝ)) ^ (2 * k) * (d * (p - q))) ≤ δ * q

namespace CoverMargin

variable {n d k m : ℕ} {p q δ : ℝ}

theorem gap (h : CoverMargin n d k p q δ) : (d : ℝ) * (p - q) < q := by
  have ha : 1 ≤ (1 + 2 * (d : ℝ)) ^ (2 * k) :=
    one_le_pow₀ (le_add_of_nonneg_right (by positivity))
  have hb := mul_le_mul_of_nonneg_right ha (mul_nonneg (Nat.cast_nonneg d)
    (sub_nonneg.mpr h.order))
  linarith [h.loss, mul_le_of_le_one_left h.positive.le h.upper, h.positive]

theorem unsafe_le (h : CoverMargin n d k p q δ) (hm : m ≤ d)
    {U : ℝ} (hu : δ * U ≤ (1 + 2 * (m : ℝ)) ^ (2 * k) * (m * (p - q))) :
    4 * U ≤ q := by
  have hmd : (m : ℝ) ≤ d := Nat.cast_le.mpr hm
  have hb : 1 + 2 * (m : ℝ) ≤ 1 + 2 * d :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hmd (by norm_num))
  have ht := mul_le_mul (pow_le_pow_left₀ (by positivity) hb (2*k))
    (mul_le_mul_of_nonneg_right hmd (sub_nonneg.mpr h.order))
    (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr h.order)) (by positivity)
  apply le_of_mul_le_mul_left _ h.accuracy
  linarith [h.loss]

theorem missed_le (h : CoverMargin n d k p q δ) (hm : m ≤ d) :
    4 * (n * ((branches m (k + 1) : ℝ) * δ)) ≤ q := by
  rw [← mul_assoc]
  have hb := (branches_le m (k + 1)).trans (Nat.pow_le_pow_left (Nat.succ_le_succ hm) _)
  have hb' : (branches m (k + 1) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast hb
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb' h.accuracy.le)
    (by positivity : (0 : ℝ) ≤ 4 * n)).trans h.tree

theorem impossible (h : CoverMargin n d k p q δ) (hm : m ≤ d)
    {U Y : ℝ} (he : Y + U = q)
    (hu : δ * U ≤ (1 + 2 * (m : ℝ)) ^ (2 * k) * (m * (p - q)))
    (hy : (k : ℝ) * Y ≤ n + k * (n * ((branches m (k + 1) : ℝ) * δ))) :
    False := by
  have hk := (Nat.cast_pos.mpr h.cutoff : (0 : ℝ) < k)
  have hm₁ := mul_le_mul_of_nonneg_left (h.missed_le hm) hk.le
  have hu₁ := mul_le_mul_of_nonneg_left (h.unsafe_le hm hu) hk.le
  have hp := mul_pos hk h.positive
  linarith [h.density, congrArg (fun z => (k : ℝ) * z) he]

end CoverMargin

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {a b x : σ} {H t m n u k d L : ℕ} {δ : ℝ}

/-- B5.7.8. The two supply rules are inconsistent for a distant pair
when the packing values have small drop. -/
theorem supplies_impossible
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hf : Far A a b (t + 2 * H + H))
    (h : Supply A a b t H u m) (h' : Supply A b a t H u n)
    (hm : 0 < m) (hmd : m ≤ d) (hnd : n ≤ d)
    (hl : L + u + 2 * k * u ≤ H) (ht : u + d * u + 2 * Fintype.card σ ≤ H)
    (hmarg : CoverMargin (Fintype.card σ) d k
      (capacity A L) (capacity A (L + u + 2 * k * u)) δ) :
    False := by
  let p := optimum A L Finset.univ
  let q := optimum A (L + u + 2 * k * u) Finset.univ
  have hu : u ≤ H := by omega
  have hL : L ≤ H := by omega
  have h₀ : L + u ≤ L + u + 2 * k * u := by omega
  have heq := h.size_eq h' p q hu hL h₀ hmd hnd hmarg.gap
  subst n
  obtain ⟨x, S, hp⟩ := exists_presentation h h'
    (by have := Nat.mul_le_mul_right u hmd; omega)
  let G := Good p a b (t + 2 * H) m δ
  let Y := Safe A a b (t + 2 * H) H m G (2 * k)
  have hub := h.unsafe_mass h' p hm hu hl hmarg.accuracy.le q.feasible
    (q.total.trans_le hmarg.order)
  rw [q.total] at hub
  refine hmarg.impossible hmd
    ((weight_complement q.row Y).trans q.total) hub ?_
  refine cover_sum p hL hmarg.accuracy.le (q.feasible.mono (by omega))
    (t := t + 2 * H) (a := a) (b := b) ?_
  intro C hc y hy hg
  exact hp.detect hf (C.cell.mono hL) hm hconn hsync hc hy hg

end Cerny.Fan
