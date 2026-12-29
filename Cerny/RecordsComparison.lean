module

public import Cerny.RecordsStationary
public import Cerny.RecordsLaw
public import Cerny.RecordsLength
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Choose

/-!
# Part 1.4. Simultaneous comparison of probability rows

A heavy residual coordinate is routed to a target drawn from the stationary
law of the second row's route kernel. This adds a fraction 1/n of the
remaining coefficient at cost at most n per iteration.
-/

@[expose] public section

open Cerny

namespace Cerny.FiniteLaw

variable {σ : Type*} [Fintype σ]

theorem heavy_residual [Nonempty σ] (a b : FiniteLaw σ) (c : ℝ) :
    ∃ i, (1 - c) / Fintype.card σ ≤ a.wt i - c * b.wt i := by
  let r (i : σ) := a.wt i - c * b.wt i
  obtain ⟨i, _, hi⟩ := Finset.univ.exists_max_image r Finset.univ_nonempty
  have hr : ∑ j, r j = 1 - c := by
    simp only [r, Finset.sum_sub_distrib, ← Finset.mul_sum, a.sum_eq_one, b.sum_eq_one, mul_one]
  refine ⟨i, ?_⟩
  have hpos : 0 < (Fintype.card σ : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hpos, ← hr, mul_comm]
  have hsum := Finset.sum_le_sum hi
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, r] using hsum

theorem transport_residual (a b : FiniteLaw σ) (c : ℝ)
    (h : ∀ x, c * b.wt x ≤ a.wt x) (i : σ) (f : σ → σ) (y : σ) :
    (a.wt i - c * b.wt i) * flag (f i = y) ≤
      (a.transport f).wt y - c * (b.transport f).wt y := by
  rw [wt_transport, wt_transport, mean, mean, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have he (x : σ) : a.wt x * flag (f x = y) - c * (b.wt x * flag (f x = y)) =
      (a.wt x - c * b.wt x) * flag (f x = y) := by ring
  simp_rw [he]
  exact Finset.single_le_sum
    (f := fun x => (a.wt x - c * b.wt x) * flag (f x = y))
    (fun x _ => mul_nonneg (sub_nonneg.mpr (h x)) (flag_nonneg _)) (Finset.mem_univ i)

end Cerny.FiniteLaw

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] (A : DFA α σ)

theorem dominates_step (hc : A.StronglyConnected)
    (a b : FiniteLaw σ) (c : ℝ) (h : ∀ x, c * b.wt x ≤ a.wt x) :
    ∃ (d : FiniteLaw σ) (V : σ → List α),
      (∀ i, (V i).length ≤ Fintype.card σ) ∧
      ∀ y, (c + (1 - c) / Fintype.card σ) * (A.wordLaw d V b).wt y ≤
        (A.wordLaw d V a).wt y := by
  let _ : Nonempty σ := ⟨A.start⟩
  obtain ⟨i, hi⟩ := a.heavy_residual b c
  choose V hV hlen using hc.short_route i
  let f (z x : σ) := A.evalFrom x (V z)
  let P (z : σ) := b.transport (f z)
  obtain ⟨d, hd⟩ := FiniteLaw.exists_stationary P
  refine ⟨d, V, fun z => (hlen z).trans (Nat.sub_le _ _), ?_⟩
  intro y
  have hdiff (z : σ) : (1 - c) / Fintype.card σ * flag (z = y) ≤
      (a.transport (f z)).wt y - c * (P z).wt y := by
    have hres := a.transport_residual b c h i (f z) y
    have hf : f z i = z := hV z
    rw [hf] at hres
    exact (mul_le_mul_of_nonneg_right hi (flag_nonneg _)).trans hres
  have havg := d.mean_mono hdiff
  rw [FiniteLaw.mul_mean, FiniteLaw.mean_sub, FiniteLaw.mul_mean] at havg
  have hid : d.mean (fun z => flag (z = y)) = d.wt y := d.wt_transport_id y
  rw [hid, ← hd y] at havg
  change (c + (1 - c) / Fintype.card σ) * d.mean (fun z => (P z).wt y) ≤
    d.mean (fun z => (a.transport (f z)).wt y)
  rw [add_mul, add_comm]
  exact le_sub_iff_add_le.mp havg

theorem WordComparison.mono {A : DFA α σ} {L : ℕ} {c c' : ℝ}
    (h : A.WordComparison L c) (hle : c' ≤ c) : A.WordComparison L c' := by
  intro a b
  obtain ⟨Ω, hΩ, d, W, hl, hd⟩ := h a b
  exact ⟨Ω, hΩ, d, W, hl, fun y =>
    (mul_le_mul_of_nonneg_right hle ((A.wordLaw d W b).nonneg y)).trans (hd y)⟩

theorem WordComparison.step {A : DFA α σ} {L : ℕ} {c : ℝ}
    (h : A.WordComparison L c) (hc : A.StronglyConnected) :
    A.WordComparison (L + Fintype.card σ) (c + (1 - c) / Fintype.card σ) := by
  intro a b
  obtain ⟨Ω, hΩ, d, W, hl, hd⟩ := h a b
  obtain ⟨e, V, he, hnew⟩ := A.dominates_step hc (A.wordLaw d W a) (A.wordLaw d W b) c hd
  refine ⟨Ω × σ, inferInstance, d.prod e, fun ij => W ij.1 ++ V ij.2, ?_, ?_⟩
  · intro ij
    rw [List.length_append]
    exact Nat.add_le_add (hl _) (he _)
  intro y
  rw [wt_wordLaw_append, wt_wordLaw_append]
  exact hnew y

theorem StronglyConnected.wordComparison {A : DFA α σ} (hc : A.StronglyConnected)
    (J : ℕ) : A.WordComparison (J * Fintype.card σ)
      (1 - (1 - 1 / (Fintype.card σ : ℝ)) ^ J) := by
  induction J with
  | zero =>
    intro a b
    refine ⟨σ, inferInstance, FiniteLaw.point A.start, fun _ => [], fun i => Nat.zero_le _, ?_⟩
    intro y
    simpa only [wt_wordLaw_nil, pow_zero, sub_self, zero_mul] using a.nonneg y
  | succ J ih =>
    rw [Nat.succ_mul]
    apply (ih.step hc).mono
    rw [pow_succ]
    exact le_of_eq (by ring)

theorem geometric_gain {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (J : ℕ)
    (hJ : (J : ℝ) * x ≤ 1) :
    (J : ℝ) * x / 2 ≤ 1 - (1 - x) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.cast_succ] at hJ ⊢
    have hJ' : (J : ℝ) * x ≤ 1 := by linarith
    have hl := mul_le_mul_of_nonneg_right (ih hJ') (sub_nonneg.mpr hx')
    have hu := mul_le_mul_of_nonneg_right hJ' hx
    rw [pow_succ]
    linarith only [hl, hu]

theorem StronglyConnected.short_comparison {A : DFA α σ} (hc : A.StronglyConnected)
    {J : ℕ} (hJ : J ≤ Fintype.card σ) :
    A.WordComparison (J * Fintype.card σ) ((J : ℝ) / (2 * Fintype.card σ)) := by
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast A.card_pos
  have hn' : (0 : ℝ) < Fintype.card σ := by linarith
  have hJ' : (J : ℝ) ≤ Fintype.card σ := by exact_mod_cast hJ
  have hx : 0 ≤ 1 / (Fintype.card σ : ℝ) := by positivity
  have hx' : 1 / (Fintype.card σ : ℝ) ≤ 1 := (div_le_one hn').mpr hn
  have hm : (J : ℝ) * (1 / Fintype.card σ) ≤ 1 := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_one hn').mpr hJ'
  apply (hc.wordComparison J).mono
  exact (show (J : ℝ) / (2 * Fintype.card σ) =
      (J : ℝ) * (1 / Fintype.card σ) / 2 by ring).trans_le
    (geometric_gain hx hx' J hm)

theorem StronglyConnected.quadratic_comparison {A : DFA α σ} (hc : A.StronglyConnected) :
    A.WordComparison (Fintype.card σ ^ 2) (1 / 2) := by
  have hn : (0 : ℝ) < Fintype.card σ := by exact_mod_cast A.card_pos
  rw [sq]
  apply (hc.short_comparison (J := Fintype.card σ) le_rfl).mono
  rw [le_div_iff₀ (by positivity)]
  linarith

end DFA
