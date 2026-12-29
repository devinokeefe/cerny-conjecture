module

public import Cerny.RatioTwoEdge

/-!
# Physical ratio two. Shared endpoints force agreement on the entire list

A pair retained in any one realization obeys every sum test.
Two edges through one endpoint can come from different realizations.
The positive floor makes their opposite endpoints indistinguishable
in the support masks for all the return words.
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Finset Diffuse Pulse

variable {ι Ω : Type*} {n K : ℕ} {A : DFA ι (Fin n)} {Y X : Finset (Fin n)}
    [Fintype Ω] {d : FiniteLaw Ω} {W : Ω → List ι} {C : Ω → Finset (Fin n)}
    {B : List ι} {L : Finset (List ι)} {p : Fin n → ℝ} {c r : ℝ}

def trim (A : DFA ι (Fin n)) (p : Fin n → ℝ) (c : ℝ)
    (L : Finset (List ι)) (W : Ω → List ι) (C : Ω → Finset (Fin n)) :=
  fun i => passes A p c L (W i) (C i)

theorem color_forced (hc : 0 < c) (hf : ∀ x ∈ X, c ≤ p x)
    (hz : ∀ x ∉ X, p x = 0) (hi : ∀ v ∈ L, A.act X v ⊆ Y)
    (hs : ∀ i, ∀ z ∈ C i, (cell A Y (W i) z).card = 2)
    (y x z : Fin n)
    (hx : 0 < weight A Y d W (trim A p c L W C) y x)
    (hxy : 0 < weight A Y d W (trim A p c L W C) y z) :
    pattern A X L z = pattern A X L x := by
  obtain ⟨i,h₁⟩ := edge_present hx
  obtain ⟨j,h₂⟩ := edge_present hxy
  apply eq_pattern.mpr
  intro v hv
  have e₁ := abs_lt.mp (tests (L := L) h₁ (hs i) hz (hi v hv) hv)
  have e₂ := abs_lt.mp (tests (L := L) h₂ (hs j) hz (hi v hv) hv)
  constructor
  · intro hm
    by_contra hn
    linarith only [e₁.1, e₂.2, hc, pushed_floor hc hf hz hm, pushed_zero hz hn]
  · intro hm
    by_contra hn
    linarith only [e₂.1, e₁.2, hc, pushed_floor hc hf hz hm, pushed_zero hz hn]

theorem small_sites (hc : 0 < c) (hf : ∀ x ∈ X, c ≤ p x)
    (hz : ∀ x ∉ X, p x = 0) (hX : X ⊆ A.fullImage B) (hL : ∀ v ∈ L, IsReturn B v)
    (hs : ∀ i, ∀ z ∈ C i, (cell A (A.fullImage B) (W i) z).card = 2)
    (hcap : ∀ x y, weight A (A.fullImage B) d W C x y ≤ r)
    (hr : 0 ≤ r) (hK : K*r ≤ 1/2) :
    ((sites A B X L K).card : ℝ) ≤ 2 * (A.rank B -
      2 * d.mean (fun i => ((trim A p c L W C i).card:ℝ))) := by
  classical
  let C' := trim A p c L W C
  have hs' (i) (z) (hz : z ∈ C' i) :
      (cell A (A.fullImage B) (W i) z).card = 2 := hs i z (mem_filter.mp hz).1
  rw [← weight_total d hs']
  apply common_bound (Y := A.fullImage B) (f := pattern A X L)
    (J := weight A (A.fullImage B) d W C')
    (fun _ _ _ _ => d.prob_nonneg _) (fun _ _ _ _ => weight_symm _ _) ?_ ?_ ?_ hr hK
  · intro y _
    rw [weight_sum d hs']
    exact d.prob_le_one _
  · intro y _ x _
    refine (d.prob_mono ?_).trans (hcap y x)
    rintro i ⟨hy,hx,hne,he,hm⟩
    exact ⟨hy,hx,hne,he,(mem_filter.mp hm).1⟩
  · intro y _ x _ z _
    exact color_forced hc hf hz (fun v hv => act_inside hX (hL v hv)) hs y x z

end Cerny.RatioTwo
