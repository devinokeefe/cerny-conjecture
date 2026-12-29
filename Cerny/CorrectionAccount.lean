module

public import Cerny.FiniteLaw
public import Mathlib.Tactic.Linarith

/-!
# S2(9)–(11). Composition of the two drift estimates

The one-point function f tracks the potential. The two-point function F
contains both one-point potentials and the product of the two coordinates.
The same constant h bounds the total extra decrease of F by the total
increase of f after correcting a scalar drift b. This property is closed
under independent averaging and consecutive composition.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Finset

variable {σ Ω : Type*} [Fintype σ] [Fintype Ω]

structure Account (h b : ℝ) (f g : σ → ℝ) (F G : σ → σ → ℝ) : Prop where
  one : ∀ x, 0 ≤ g x - f x + b
  two : ∃ W : σ → σ → ℝ, (∀ x y, 0 ≤ W x y) ∧
    (∀ x y, F x y ≤ G x y + 2 * b + W x y) ∧
    (∑ x, ∑ y, W x y) ≤ h * (∑ x, (g x - f x + b))

namespace Account

variable {h b c : ℝ} {f g k : σ → ℝ} {F G K : σ → σ → ℝ}

theorem refl (h : ℝ) (f : σ → ℝ) (F : σ → σ → ℝ) :
    Account h 0 f f F F :=
  ⟨by simp, fun _ _ => 0, by simp, by simp, by simp⟩

theorem trans (u : Account h b f g F G) (v : Account h c g k G K) :
    Account h (b + c) f k F K := by
  obtain ⟨U, hU, hU', hu⟩ := u.two
  obtain ⟨V, hV, hV', hv⟩ := v.two
  refine ⟨fun x => ?_, fun x y => U x y + V x y, fun x y => add_nonneg (hU x y) (hV x y),
    fun x y => ?_, ?_⟩
  · linarith only [u.one x, v.one x]
  · linarith only [hU' x y, hV' x y]
  · simp only [sum_add_distrib, sum_sub_distrib] at hu hv ⊢
    linarith only [hu, hv]

theorem mean (t : FiniteLaw Ω)
    {u v : Ω → σ → ℝ} {U V : Ω → σ → σ → ℝ}
    (z : ∀ i, Account h b (u i) (v i) (U i) (V i)) :
    Account h b (fun x => t.mean fun i => u i x)
      (fun x => t.mean fun i => v i x)
      (fun x y => t.mean fun i => U i x y)
      (fun x y => t.mean fun i => V i x y) := by
  choose W hW hW' hw using fun i => (z i).two
  refine ⟨fun x => ?_, fun x y => t.mean (fun i => W i x y),
    fun x y => t.mean_nonneg (fun i => hW i x y), fun x y => ?_, ?_⟩
  · have h1 := t.mean_nonneg fun i => (z i).one x
    simpa only [t.mean_add, t.mean_sub, t.mean_const] using h1
  · have h2 := t.mean_mono fun i => hW' i x y
    simpa only [t.mean_add, t.mean_const] using h2
  · have h3 := t.mean_mono hw
    rw [t.mean_sum univ (fun x i => ∑ y, W i x y), t.mul_mean,
      t.mean_sum univ (fun x i => v i x - u i x + b)] at h3
    have h4 (x : σ) := t.mean_sum univ (fun y i => W i x y)
    simpa only [h4, t.mean_add, t.mean_sub, t.mean_const] using h3

end Account

end Cerny.Sparse.Band
