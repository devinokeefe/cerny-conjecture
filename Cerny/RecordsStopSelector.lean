module

public import Cerny.RecordsStopReserve
public import Cerny.RecordsRouteMixer
public import Cerny.ChartReturn

/-!
# Common selector. From a sparse law to one power-short selector
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


namespace Reserve

variable {b : List ι} {r : ℝ} (z : Reserve n (A.rank b) r)
include z

theorem loss (hprice : ∀ v : List ι,
      (A.rank b : ℝ) - (A.act (A.fullImage b) v).card ≤ r/n^2 * v.length)
    (v : List ι) (hv : (v.length : ℝ) ≤ 4*((n:ℝ)^3/r^4)) :
    (A.fullImage b).card - (A.act (A.fullImage b) v).card ≤ ⌊(n:ℝ)/r^2⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_sub (A.card_act_le _ _)]
  exact (hprice v).trans (z.short_loss hv)

theorem route (hprice : ∀ v : List ι,
      (A.rank b : ℝ) - (A.act (A.fullImage b) v).card ≤ r/n^2 * v.length)
    (hb : (b.length : ℝ) ≤ (n:ℝ)^3/r^4)
    (hw : (B : ℝ) ≤ (n:ℝ)^3/r^4) (hm : HasMixer A B ρ) :
    ∃ G : Draw ι, Route A (A.fullImage b) G (B + b.length) ⌊(n:ℝ)/r^2⌋₊ ρ := by
  obtain ⟨Ω,hΩ,e,W,hl,he⟩ := hm
  refine ⟨⟨Ω,hΩ,e,fun i => W i ++ b⟩,A.fullImage_nonempty _,
    fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (W i) b),
    ?_,?_,he.suffix b⟩
  · intro i
    change (W i ++ b).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (hl i) le_rfl
  intro i
  apply z.loss hprice (W i ++ b)
  rw [List.length_append, Nat.cast_add]
  linarith only [(Nat.cast_le.mpr (hl i) : ((W i).length:ℝ) ≤ B), hw, hb,
    (Nat.cast_nonneg (α := ℝ) B)]

theorem selector {K : ℕ} {β : ℝ}
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hk : (K:ℝ) < β*n)
    (hprice : ∀ v : List ι,
      (A.rank b : ℝ) - (A.act (A.fullImage b) v).card ≤ r/n^2 * v.length)
    (hb : (b.length : ℝ) ≤ (n:ℝ)^3/r^4)
    (hw : (B : ℝ) ≤ (n:ℝ)^3/r^4) (hm : HasMixer A B ρ) (he : ρ ≤ 1/r^2)
    (hF : ∀ j, ((F.word j).length : ℝ) ≤ (n:ℝ)^3/r^4)
    (hsparse : SparseLaw A F.law F.word (2*⌈r^4⌉₊*⌈r⌉₊) (1/r)) :
    ∃ w : List ι, Universal A w K ∧ (w.length : ℝ) ≤ 11 * ((n:ℝ)^3/r^2) ∧
      (A.rank w : ℝ) ≤ A.rank b ∧ (A.rank b : ℝ) - A.rank w ≤ 11*(n/r) := by
  have hr := z.rp
  have hn := z.np
  obtain ⟨G,g⟩ := z.route hprice hb hw hm
  have ht : 1 ≤ (⌈r^4⌉₊:ℝ) * (1/r^2)^2 := by
    calc
      _ = r^4 * (1/r^2)^2 := by field_simp
      _ ≤ _ := by gcongr; exact Nat.le_ceil _
  have hu : 1/r^2 ≤ 1 := z.sq.trans (z.tiny.trans (by norm_num))
  have hC : 0 < ⌈r⌉₊ := Nat.ceil_pos.mpr hr
  have h1 := z.loss hprice
  have h2 (j : F.Ω) : ((F.word j ++ b).length : ℝ) ≤ 4 * ((n:ℝ)^3/r^4) := by
    rw [List.length_append, Nat.cast_add]
    linarith only [hF j,hb,(Nat.cast_nonneg (α := ℝ) b.length)]
  have h3 (i : G.Ω) (j : F.Ω) :
      ((G.word i ++ F.word j ++ b).length : ℝ) ≤ 4 * ((n:ℝ)^3/r^4) := by
    have hi := (Nat.cast_le.mpr (g.room i) : ((G.word i).length : ℝ) ≤ _)
    rw [Nat.cast_add] at hi
    rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
    linarith only [hi,hF j,hb,hw]
  obtain ⟨u,hl',h⟩ := g.universal hc hs hl hk (Finset.Subset.refl _)
    (by positivity) hprice hsparse (fun j => h1 _ (h2 j)) (fun i j => h1 _ (h3 i j))
    (by positivity) hu ht hC (z.error (Nat.le_ceil _) le_rfl he) (z.budget hb he)
  have hw' := z.duration hb he hl'
  refine ⟨b ++ u,h,hw',?_,?_⟩
  · rw [DFA.rank, DFA.rank, DFA.fullImage_append]
    exact Nat.cast_le.mpr (A.card_act_le _ _)
  rw [DFA.rank, DFA.rank, DFA.fullImage_append]
  refine (hprice _).trans ?_
  have hu' : (u.length : ℝ) ≤ 11 * ((n:ℝ)^3/r^2) := by
    rw [List.length_append, Nat.cast_add] at hw'
    linarith only [hw',Nat.cast_nonneg (α := ℝ) b.length]
  apply (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ r / (n:ℝ)^2)).trans_eq
  field_simp

end Reserve

end Cerny.Rowan
