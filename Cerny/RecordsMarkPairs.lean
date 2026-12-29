module

public import Cerny.RecordsMarkInsert
public import Cerny.RowanEntropy

/-! # G. Reading two trajectories of an insertion. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


theorem collapse_fee (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι)
    (h u : List ι) {x y : Fin n} (hne : x ≠ y)
    (hm : A.evalFrom x u = A.evalFrom y u) :
    flag (x ∈ A.act Y h ∧ y ∈ A.act Y h) ≤ fee A Y R h u := by
  by_cases ha : x ∈ A.act Y h ∧ y ∈ A.act Y h
  · have hne' : (A.act (A.act Y h) u).card ≠ (A.act Y h).card :=
      fun he => hne ((A.card_act_eq_iff _ _).mp he ha.1 ha.2 hm)
    have hl := lt_of_le_of_ne (A.card_act_le _ _) hne'
    have hl' : ((A.act (A.act Y h) u).card:ℝ) + 1 ≤ (A.act Y h).card := by
      exact_mod_cast hl
    rw [flag_of_true ha,fee,A.act_append]
    exact le_add_of_nonneg_of_le (FiniteLaw.lone_nonneg ..) (by linarith only [hl'])
  rw [flag_of_false ha]
  exact fee_nonneg ..

theorem move_fee (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι)
    (P : Fin n → σ) (b h u : List ι) (x y : Fin n) :
    flag (x ∈ A.act Y h ∧ y ∈ A.act Y h) *
      (dist A P R b (A.evalFrom x u) (A.evalFrom y u) - dist A P R b x y) ≤
      fee A Y R h u := by
  by_cases ha : x ∈ A.act Y h ∧ y ∈ A.act Y h
  · obtain ⟨x',hx',rfl⟩ := A.mem_act.mp ha.1
    obtain ⟨y',hy',rfl⟩ := A.mem_act.mp ha.2
    rw [flag_of_true ha,one_mul]
    let f := fun a : ↥Y → Fin n =>
      flag (P (A.evalFrom (a ⟨x',hx'⟩) b) ≠ P (A.evalFrom (a ⟨y',hy'⟩) b))
    have hf (a) : |f a| ≤ 1 := (abs_of_nonneg (flag_nonneg _)).le.trans (flag_le_one _)
    have hr := Rowan.abs_mean_le_lone (array A Y R (h++u)) (array A Y R h) hf
    rw [one_mul,FiniteLaw.lone_comm] at hr
    apply le_trans _ (fee_ge A Y R h u)
    have hc := (le_abs_self _).trans hr
    simpa only [array,arrayLaw,FiniteLaw.mean_transport,f,dist,FiniteLaw.prob,List.append_nil,
      DFA.evalFrom_of_append] using hc
  rw [flag_of_false ha,zero_mul]
  exact fee_nonneg ..

theorem Stable.pairs (z : Stable A Y T ε) (P : Fin n → σ) (b : List ι) :
    ∃ L R : Draw ι, (∀ i, (L.word i).length ≤ T) ∧ (∀ j, (R.word j).length ≤ T) ∧
      (∀ x y, x ≠ y → ∀ w : List ι, w.length ≤ n →
        ε < freq A Y L x y → A.evalFrom x w ≠ A.evalFrom y w) ∧
      ∀ x y, ∀ w : List ι, w.length ≤ n →
        freq A Y L x y * (dist A P R b (A.evalFrom x w) (A.evalFrom y w) -
          dist A P R b x y) ≤ ε := by
  obtain ⟨L,R,hL,hR,hf⟩ := z
  refine ⟨L,R,hL,hR,?_,?_⟩
  · intro x y hne w hw ht he
    exact not_lt_of_ge ((L.law.mean_mono (fun i =>
      collapse_fee A Y R (L.word i) w hne he)).trans (hf w hw)) ht
  · intro x y w hw
    have hi := (L.law.mean_mono (fun i =>
      move_fee A Y R P b (L.word i) w x y)).trans (hf w hw)
    rw [FiniteLaw.mean_mul] at hi
    exact hi

end Cerny.Marker

