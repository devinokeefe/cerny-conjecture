module

public import Cerny.FourStable

/-!
# Separation (27). The maximal invariant subspace of small support

An invariant subspace supported on at most half a chart is supported
on at most eight times the one-step loss. Therefore a sum of any two
such subspaces is still on the small side.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat
open scoped Classical

variable {n B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a : List ι} {Y : Finset (Fin n)}
    {G : Draw ι} {ρ : ℝ} {U V W : Submodule R (Fin n → R)}

structure Maximal (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W U : Submodule R (Fin n → R)) (d : ℕ) : Prop where
  sub : U ≤ W
  stable : Stable A a U
  size : (carrier U).card ≤ 8*d
  greatest : ∀ V ≤ W, Stable A a V → 2*(carrier V).card ≤ Y.card → V ≤ U

variable (g : Route A Y G B d ρ) (hg : ∀ i, ∃ v, G.word i = v++a)
    (hs : ρ + 2*d/Y.card ≤ 1/4)
include g hg hs

theorem stable_small (h : carrier V ⊆ Y) (hv : Stable A a V)
    (hc : 2*(carrier V).card ≤ Y.card) : (carrier V).card ≤ 8*d := by
  let S := carrier V
  have hi (i : G.Ω) : S.card ≤ (A.hits S (G.word i) S).card + 2*d := by
    obtain ⟨I,hI,hgo⟩ := remove_bad_origins Y ∅ (fun z => A.evalFrom z (G.word i))
    have hI' : I.card ≤ 2*d := by
      simpa only [DFA.act,card_empty,add_zero] using
        hI.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (g.loss i)) 0)
    have hsub : S ⊆ A.hits S (G.word i) S ∪ I := by
      intro x hx
      by_cases hx' : x ∈ I
      · exact mem_union_right _ hx'
      apply mem_union_left
      refine A.mem_hits.mpr ⟨hx,?_⟩
      have hz : V.map (push R A (G.word i)) ≤ V := by
        obtain ⟨v,he⟩ := hg i
        rw [he]
        exact Submodule.map_le_iff_le_comap.mpr fun b hb => hv v b hb
      exact carrier_mono hz (carrier_single h hx (hgo x (h hx) hx').1)
    exact (card_le_card hsub).trans
      ((card_union_le _ _).trans (add_le_add le_rfl hI'))
  have hpt : (S.card:ℝ) - 2*d ≤ G.law.mean
      (fun i => ((A.hits S (G.word i) S).card:ℝ)) := by
    apply G.law.le_mean
    intro i
    rw [sub_le_iff_le_add]
    exact_mod_cast hi i
  have hq : ρ + (2*d + (S.card:ℝ))/Y.card ≤ 3/4 := by
    have hx : 2*(S.card:ℝ) ≤ Y.card := by exact_mod_cast hc
    have hy : (S.card:ℝ)/Y.card ≤ 1/2 := by
      rw [div_le_iff₀ g.positive]
      linarith only [hx]
    rw [add_div]
    linarith only [hs,hy]
  have hbound := (hpt.trans (g.hits S S)).trans
    (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg S.card))
  have hx : (S.card:ℝ) ≤ 8*d := by linarith only [hbound]
  exact_mod_cast hx

theorem exists_maximal (hw : carrier W ⊆ Y) (hroom : 32*d ≤ Y.card) :
    ∃ U, Maximal A Y a W U d := by
  let P : ℕ → Prop := fun k => ∃ U ≤ W, Stable A a U ∧
    2*(carrier U).card ≤ Y.card ∧ finrank R U = k
  have h₀ : P 0 := by
    have hz : carrier (⊥ : Submodule R (Fin n → R)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨b,hb,hn⟩ := mem_carrier.mp hx
      exact hn (congrFun (show b = 0 from hb) x)
    refine ⟨⊥,bot_le,?_,by simp [hz],finrank_bot ..⟩
    intro v b hb
    change push R A (v++a) b = 0
    rw [show b = 0 from hb,map_zero]
  let k := Nat.findGreatest P (finrank R W)
  have h₁ : P k := Nat.findGreatest_spec (Nat.zero_le _) h₀
  obtain ⟨U,hu,hu',hsmall,hk⟩ := h₁
  have hub := stable_small g hg hs ((carrier_mono hu).trans hw) hu' hsmall
  refine ⟨U,hu,hu',hub,?_⟩
  intro V hv hv' hh
  have hvb := stable_small g hg hs ((carrier_mono hv).trans hw) hv' hh
  have hl : U ⊔ V ≤ W := sup_le hu hv
  have hcard : 2*(carrier (U ⊔ V)).card ≤ Y.card := by
    rw [carrier_sup]
    have := card_union_le (carrier U) (carrier V)
    omega
  have hle : finrank R ↥(U ⊔ V) ≤ k :=
    Nat.le_findGreatest (P:=P) (Submodule.finrank_mono hl)
      ⟨_,hl,hu'.sup hv',hcard,rfl⟩
  rw [← hk] at hle
  exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_le le_sup_left hle).symm

end Cerny.Four
