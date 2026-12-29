module

public import Cerny.RecordsStopSmall

/-!
# Common selector. One final merger for all real witnesses

The initial return need not be fixed before choosing the witness.
The last merger is common to every test with a small nonempty fibre.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {K t D C : ℕ} {b u : List ι} {β ε p₀ τ : ℝ} {r : Fin n → ℝ}

theorem zero_of_merged (hs : rowSupport r ⊆ U) (hz : ∑ x, r x = 0)
    (h : ∀ x ∈ U, A.evalFrom x u = A.evalFrom A.start u) : A.pushRow u r = 0 := by
  funext y
  have he (x : Fin n) : (if A.evalFrom x u = y then r x else 0) =
      if A.evalFrom A.start u = y then r x else 0 := by
    by_cases hx : x ∈ U
    · rw [h x hx]
    simp only [support_subset_iff.mp hs x hx, ite_self]
  rw [DFA.pushRow_apply]
  simp_rw [he]
  by_cases hh : A.evalFrom A.start u = y <;> simp [hh,hz]

theorem universal_of_merged (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hY : A.fullImage b ⊆ Y)
    (h : ∀ x ∈ roots A K Y n, A.evalFrom x u = A.evalFrom A.start u) :
    Universal A (b ++ u) K := by
  intro t y hy hk r hz v
  have hr : Witness A K r := ⟨t,y,hy,hk,hz⟩
  rw [← List.append_assoc, DFA.pushRow_append]
  let p := A.pushRow (v ++ b) r
  have hp : Witness A K p := hr.push _
  have hsub : rowSupport p ⊆ Y :=
    (pushRow_support (A := A) _ (Finset.subset_univ _)).trans
      ((A.fullImage_append_subset v b).trans hY)
  apply zero_of_merged _ (hp.zero hc hs) h
  intro x hx
  exact mem_possible.mpr ⟨hsub hx, p, ⟨hp, (Finset.card_le_univ _).trans_eq
    (Fintype.card_fin n)⟩, hsub, mem_rowSupport.mp hx⟩

theorem Route.universal (g : Route A Y G B d ρ)
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hb : (K:ℝ) < β * n)
    (hY : A.fullImage b ⊆ Y)
    (hp : 0 ≤ p₀) (hprice : ∀ v : List ι,
      (Y.card : ℝ) - (A.act Y v).card ≤ p₀ * v.length)
    (hsparse : SparseLaw A F.law F.word (2*t*C) ε)
    (hfirst : ∀ j, Y.card - (A.act Y (F.word j ++ b)).card ≤ D)
    (hsecond : ∀ i j, Y.card - (A.act Y (G.word i ++ F.word j ++ b)).card ≤ D)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1) (ht : 1 ≤ (t : ℝ) * τ^2)
    (hC : 0 < C)
    (hε : ε + (ρ + (2 * d + (n / (C : ℝ) + D)) / Y.card) ≤ 1/4)
    (hbudget : 4 * (D:ℝ) + 7 * allowance Y.card d ρ +
      8 * seedPrice n p₀ τ b < Y.card) :
    ∃ u : List ι, (u.length : ℝ) ≤ allowance Y.card d ρ * n.choose 2 ∧
      Universal A (b ++ u) K := by
  have hr : (routePair G F b).Returns A Y := by
    rintro ⟨i,j⟩
    exact (A.act_subset_fullImage _ _).trans
      ((A.fullImage_append_subset (G.word i ++ F.word j) b).trans hY)
  have he : ((roots A K Y n).card : ℝ) ≤ allowance Y.card d ρ :=
    g.small hc hs hl hb hr (g.thin hfirst hC hsparse)
      (fun i => hsecond i.1 i.2) hY hp hprice hτ hu ht hε hbudget n
  obtain ⟨u,hl',h⟩ := Sparse.merge_to_root hs (roots A K Y n) A.start
  rw [Fintype.card_fin] at hl'
  refine ⟨u, ?_, universal_of_merged hc hs hY h⟩
  have hh := (Nat.cast_le.mpr hl' : (u.length : ℝ) ≤ _)
  rw [Nat.cast_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _))

end Cerny.Rowan
