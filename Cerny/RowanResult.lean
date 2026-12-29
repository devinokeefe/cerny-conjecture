module

public import Cerny.RowanPrice
public import Cerny.RecordsStopResult

/-!
# Rowan (1)–(8). The large support conclusion on one sequence

All scales are chosen after the pre-two chart has been fixed. The
selector itself is arbitrary among those with the stated universal
tests. No reindexing of the sequence is required.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.First

open Stat Filter
open scoped Topology

universe u

variable {S : Sequence.{u}} {x ξ : ℝ} (f : First S x ξ) (D : S.ProfileDrop)

def Y (i : ℕ) := (S.A i).fullImage (f.a i)

/-- Missing support is bounded directly in terms of the loss at one
mixer block. -/
def Large (s : Selector S D.z) : Prop :=
  ∀ᶠ i in atTop,
    ((f.Y i \ possible (f.Y i) (Null (S.A i) (s.D i))).card : ℝ) ≤
      2 * ((f.Y i).card * f.ρ i + 4 * f.d i)

theorem large_support (hx : 0 < x) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4)
    (s : Selector S D.z) : f.Large D s := by
  obtain ⟨j, hj, _, hm⟩ := f.multiple D hx hξ
  have hk : 1 ≤ j * D.k := Nat.mul_pos hj (by have := D.two_le; omega)
  obtain ⟨τ, hτ, hex⟩ := small_support.{u} hk (half_pos D.pos) hξ hξ'
  have hβ' : 0 < D.z/2/4 := by linarith only [D.pos]
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / (D.z/2/4))
  have hK' : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have hK'' : 1 / (K:ℝ) ≤ D.z/2/4 := by
    rw [div_le_iff₀ hK', mul_comm]
    exact ((div_lt_iff₀ hβ').mp hK).le
  obtain ⟨Q, w, hQ, hw, hd, hl⟩ := choose D hξ
  have he := f.setting D hξ hm hQ hw hd hl (Nat.cast_pos.mp hK') hK'' hτ
  filter_upwards [he, s.tests K, S.grows.eventually hex] with i hi ht h
  let _ := S.finite i
  exact (h hi).2 _ ht

/-- A common choice of an integer multiplier and a selector, retaining
the density and length guarantees in Selector. -/
theorem support (hx : 0 < x) (hξ : 0 < ξ) (hξ' : ξ ≤ 1/4) :
    ∃ (j : ℕ) (s : Selector S D.z), 1 ≤ j ∧
      x = j*D.x ∧ x = (j*D.k:ℕ)*D.z ∧ f.Large D s := by
  obtain ⟨s⟩ := D.selector
  obtain ⟨j, hj, he, hk⟩ := f.multiple D hx hξ
  exact ⟨j, s, hj, he, hk, f.large_support D hx hξ hξ' s⟩

end Cerny.Rowan.First
