module

public import Cerny.ChartLocal
public import Cerny.ChartOptimize

/-!
# Case B, Part 6.4. The deterministic terminal partition

Optimize the rank minus the hinge penalty plus three times the length
cost through total cost 3E. The attained cost leaves at least one unit
of room. Every comparison with a prepended word of cost at most one
therefore lies in the optimization domain.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω) (W : Ω → List α)

structure Terminal (τ p E : ℝ) where
  ℓ : List α
  effort : p * ℓ.length ≤ 3 * E - 1
  rank : |(A.rank ℓ : ℝ) - R.card| ≤ 3 * E
  defect : (∑ y ∈ A.fullImage ℓ, |A.pushRow ℓ (meanCounts A R d W) y - 1|) ≤ 9 * E
  compare : ∀ u : List α, p * u.length ≤ 1 →
    penalty A τ (meanCounts A R d W) (u ++ ℓ) - penalty A τ (meanCounts A R d W) ℓ ≤
      3 * (p * u.length)

variable {A R W} {w : List α} {p E τ : ℝ}

theorem terminal_local (hp : 0 ≤ p) (ht : 0 ≤ τ) (hE : 1 + p * w.length ≤ E)
    (hW : ∀ i, p * (W i).length ≤ 1)
    (hloss : ∀ u : List α, p * u.length ≤ 3 * E + 1 →
      (A.rank w : ℝ) - A.rank (w ++ u) ≤ p * u.length) :
    Nonempty (Terminal A (A.fullImage w) d W τ p E) := by
  let R := A.fullImage w
  let m := meanCounts A R d W
  have h0 : 1 ≤ E := (le_add_of_nonneg_right (mul_nonneg hp (Nat.cast_nonneg _))).trans hE
  obtain ⟨ℓ, hℓ, hopt⟩ := exists_terminal_min A hp (by linarith only [h0] : 0 ≤ 3 * E) τ m
  have hcomp := hopt w (by linarith only [hE, h0])
  have hle : (A.rank ℓ : ℝ) - penalty A τ m ℓ + 3 * (p * ℓ.length) ≤
      R.card + 3 * (E - 1) := by
    unfold objective at hcomp
    change (A.rank ℓ : ℝ) - penalty A τ m ℓ + 3 * (p * ℓ.length) ≤
      A.rank w + 3 * (E - 1)
    linarith only [hcomp, hE, penalty_nonneg A τ m w]
  have hr (u : List α) (hu : p * u.length ≤ 3 * E + 1) :
      (R.card : ℝ) - (A.act R u).card ≤ p * u.length := by
    simpa only [R, DFA.rank, DFA.fullImage_append] using hloss u hu
  obtain ⟨hrank, hpen, hdev⟩ := terminal_estimates (d := d) ht hW hr hℓ
  change penalty A τ m ℓ ≤ 1 + p * ℓ.length at hpen
  have hlen : p * ℓ.length ≤ 3 * E - 1 := by linarith only [hrank, hpen, hle]
  have hrank' : (A.rank ℓ : ℝ) - R.card ≤ 3 * E := by
    linarith only [hle, hpen, mul_nonneg hp (Nat.cast_nonneg ℓ.length : 0 ≤ (ℓ.length : ℝ))]
  refine ⟨⟨ℓ, hlen, abs_le.mpr ⟨by linarith only [hrank, hlen], hrank'⟩, ?_, ?_⟩⟩
  · exact hdev.trans (by linarith only [hrank', hlen])
  · intro u hu
    have h := hopt (u ++ ℓ) (by
      rw [List.length_append, Nat.cast_add, mul_add]
      linarith only [hu, hlen])
    simp only [objective, List.length_append, Nat.cast_add, mul_add] at h
    have hsub : (A.rank (u ++ ℓ) : ℝ) ≤ A.rank ℓ :=
      Nat.cast_le.mpr (A.rank_append_le_right _ _)
    change penalty A τ m (u ++ ℓ) - penalty A τ m ℓ ≤ 3 * (p * u.length)
    linarith only [hsub, h]

theorem terminal_of_price (hp : 0 ≤ p) (ht : 0 ≤ τ) (hE : 1 + p * w.length ≤ E)
    (hW : ∀ i, p * (W i).length ≤ 1) (h : A.PriceMinimizer p w) :
    Nonempty (Terminal A (A.fullImage w) d W τ p E) :=
  terminal_local d hp ht hE hW (fun u _ => h.loss_append u)

end Cerny.Chart
