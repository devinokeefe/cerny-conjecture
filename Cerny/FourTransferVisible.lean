module

public import Cerny.FourTransferCharge

/-! # Coupling (70). Counting visible binary choices on a common lift -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

variable {x y : Fin n → Fin n}

theorem bits (hc : 2^X.card ≤ (A.orderedReturns b h).card)
    (he : Real.log ((A.orderedReturns b h).card:ℝ) ≤ E) : (X.card:ℝ) ≤ 2*E := by
  have hl := Real.log_le_log (by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hc)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at hl
  have hh : (1:ℝ)/2 ≤ Real.log 2 := by
    linarith only [Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))]
  linarith only [hl,he,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) X.card)]

theorem visible (m : Menu A a t X x y)
    (hl : w.length + t + a.length + v.length ≤ h)
    (hs : Z ⊆ X) (hit : Z ⊆ A.act (A.fullImage b) w)
    (hd : ∀ i ∈ Z, A.evalFrom (x i) (v++b) ≠ A.evalFrom (y i) (v++b)) :
    2^Z.card ≤ (A.orderedReturns b h).card := by
  choose f hf he using m.choices
  let u := fun I => ((w ++ (f I ++ a)) ++ v)
  let W := fun I (z : ↥(A.fullImage b)) => A.evalFrom z.val (u I ++ b)
  have hw (I) : W I ∈ A.orderedReturns b h := by
    refine (A.mem_orderedReturns b).mpr ⟨u I,?_,rfl⟩
    have := hf I
    simp only [u,List.length_append]
    omega
  have hi : Set.InjOn W ↑Z.powerset := by
    intro I hI J hJ h
    ext i
    by_cases hz : i ∈ Z
    · obtain ⟨z,hz',he'⟩ := A.mem_act.mp (hit hz)
      have hk (K : Finset (Fin n)) :
          W K ⟨z,hz'⟩ = A.evalFrom (x i) (v++b) ↔ i ∈ K := by
        have hh : W K ⟨z,hz'⟩ = A.evalFrom (if i ∈ K then x i else y i) (v++b) := by
          simp only [W,u,DFA.evalFrom_of_append,he']
          have hp := he K i (hs hz)
          rw [DFA.evalFrom_of_append] at hp
          rw [hp]
        rw [hh]
        by_cases h : i ∈ K
        · simp [h]
        simp [h,(hd i hz).symm]
      rw [← hk I,← hk J,h]
    exact iff_of_false (fun h => hz ((mem_powerset.mp hI) h))
      (fun h => hz ((mem_powerset.mp hJ) h))
  rw [← card_powerset]
  exact card_le_card_of_injOn W (fun _ _ => hw _) hi

theorem menu_seen (g : Route A (A.fullImage a) G B d ρ)
    (hu : α*n ≤ A.rank b) (hl : B+t+a.length+T ≤ h)
    (he : Real.log ((A.orderedReturns b h).card:ℝ) ≤ E)
    (hloss : ∀ w : List ι, w.length ≤ h →
      (↑(A.rank b - (A.act (A.fullImage b) (w++b)).card):ℝ) ≤ D)
    (m : Menu A a t X x y) (v : List ι) (hv : v.length ≤ T) :
    α * ∑ i ∈ X, Short.seen A b (x i) (y i) v ≤ transferFee n d ρ D + 2*E := by
  unfold Short.seen Short.apart
  rw [sum_flag_eq]
  let J := X.filter fun i => A.evalFrom (x i) (v++b) ≠ A.evalFrom (y i) (v++b)
  have hsub : J ⊆ X := filter_subset _ _
  refine coverage g (hsub.trans m.sub) (U:=A.fullImage b) hu ?_
  intro j
  let K := J ∩ A.act (A.fullImage b) (G.word j)
  have hc : (K.card:ℝ) ≤ 2*E := by
    refine bits (visible m (w:=G.word j) (v:=v) ?_
      (inter_subset_left.trans hsub) inter_subset_right ?_) he
    · have := g.room j
      omega
    exact fun i hi => (mem_filter.mp (mem_inter.mp hi).1).2
  have hh : A.hits (A.fullImage b) (G.word j) J ⊆ A.hits (A.fullImage b) (G.word j) K := by
    intro x hx
    obtain ⟨hx,ht⟩ := A.mem_hits.mp hx
    exact A.mem_hits.mpr ⟨hx,mem_inter.mpr ⟨ht,A.mem_act.mpr ⟨x,hx,rfl⟩⟩⟩
  refine (Nat.cast_le.mpr (card_le_card hh)).trans (hit_charge (w:=b) (hloss _
    ((g.room j).trans (by omega))) ((Nat.cast_le.mpr (A.card_act_le K b)).trans hc))

end Cerny.Four
