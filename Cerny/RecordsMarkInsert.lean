module

public import Cerny.RecordsMarkGame

/-! # G. Joint entropy and rank control by insertion. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


/-- Both laws run over short physical words. A single pair works
simultaneously for all inserted words up to n letters. -/
def Stable (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (T : ℕ) (ε : ℝ) : Prop :=
  ∃ L R : Draw ι, (∀ i, (L.word i).length ≤ T) ∧ (∀ j, (R.word j).length ≤ T) ∧
    ∀ u : List ι, u.length ≤ n → L.law.mean (fun i => fee A Y R (L.word i) u) ≤ ε

theorem entropy_floor (hn : ¬ Stable A Y T ε) (hε : 0 ≤ ε) (hu : ε ≤ 1)
    (i : ℕ) (hi : i*n ≤ T) :
    ∃ R : Draw ι, (∀ j, (R.word j).length ≤ i*n) ∧
      ∀ h : List ι, h.length + i*n ≤ T →
        (i:ℝ) * (ε^2/16) ≤ (array A Y R h).entropy + (A.act Y h).card := by
  induction i with
  | zero =>
    refine ⟨Draw.pure [], fun _ => Nat.zero_le _, ?_⟩
    intro h _
    rw [Nat.cast_zero, zero_mul]
    exact add_nonneg (FiniteLaw.entropy_nonneg _) (Nat.cast_nonneg _)
  | succ i ih =>
    simp only [Nat.succ_mul] at hi ⊢
    obtain ⟨R,hR,hcost⟩ := ih (by omega)
    let K := T - (i*n + n)
    obtain ⟨L,U,hL,hU,hgame⟩ := fee_game A Y R K
    have hbad : ¬ ∀ u : List ι, u.length ≤ n →
        L.law.mean (fun j => fee A Y R (L.word j) u) ≤ ε := by
      intro hs
      exact hn ⟨L,R,fun j => (hL j).trans (Nat.sub_le ..),
        fun j => (hR j).trans (by omega),hs⟩
    push Not at hbad
    obtain ⟨u,hshort,hgap⟩ := hbad
    refine ⟨update U R,lazyWords_length hU hR,?_⟩
    intro h hh
    rw [Nat.cast_succ,add_mul,one_mul]
    apply update_gain (U:=U) hε hu (hcost h (by omega)) _
      (hgap.le.trans (hgame h u (by unfold K; omega) hshort))
    intro j
    apply hcost
    rw [List.length_append]
    have := hU j
    omega

theorem cap (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (hn : 1 ≤ (n:ℝ)) :
    (array A Y R []).entropy + (A.act Y []).card ≤ (n:ℝ) * Real.log n + n := by
  have hc := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin n)
  have hx : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr hc
  have hcard : ((A.act Y []).card:ℝ) ≤ n :=
    Nat.cast_le.mpr ((A.card_act_le Y []).trans hc)
  let p := array A Y R []
  obtain ⟨x⟩ := p.exists_sample
  have he := p.entropy_le_log_card Finset.univ ⟨x,Finset.mem_univ x⟩ (fun _ _ => Finset.mem_univ _)
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Nat.cast_pow, Real.log_pow] at he
  exact add_le_add (he.trans (mul_le_mul_of_nonneg_right hx (Real.log_nonneg hn))) hcard

theorem insertion (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (hn : 1 ≤ (n:ℝ)) (hε : 0 ≤ ε) (hu : ε ≤ 1)
    (hi : i*n ≤ T) (hg : (n:ℝ)*Real.log n+n < (i:ℝ)*(ε^2/16)) :
    Stable A Y T ε := by
  by_contra h
  obtain ⟨R,_,hr⟩ := entropy_floor h hε hu i hi
  exact not_lt_of_ge ((hr [] (by simpa using hi)).trans (cap A Y R hn)) hg

end Cerny.Marker

