module

public import Cerny.RecordsStopArrays
public import Cerny.MarkerMetric

/-! # G. Minimax insertion with a separate charge for rank loss. -/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Short

universe u v

variable {n i B T : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {L R : Draw ι} {b : List ι} {ε : ℝ}


def array (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (h : List ι) :=
  arrayLaw A Y R.law R.word h []

def fee (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (h u : List ι) :=
  (array A Y R h).lone (array A Y R (h ++ u)) +
    (((A.act Y h).card : ℝ) - (A.act Y (h ++ u)).card)

theorem fee_ge (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (h u : List ι) :
    (array A Y R h).lone (array A Y R (h ++ u)) ≤ fee A Y R h u := by
  apply le_add_of_nonneg_right
  rw [A.act_append]
  exact sub_nonneg.mpr (Nat.cast_le.mpr (A.card_act_le _ _))

theorem fee_nonneg (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (h u : List ι) :
    0 ≤ fee A Y R h u := (FiniteLaw.lone_nonneg ..).trans (fee_ge ..)

theorem fee_congr (Y : Finset (Fin n)) (R : Draw ι) {h h' u u' : List ι}
    (hh : ∀ x, A.evalFrom x h = A.evalFrom x h')
    (hu : ∀ x, A.evalFrom x u = A.evalFrom x u') :
    fee A Y R h u = fee A Y R h' u' := by
  have ha : A.act Y h = A.act Y h' := by
    unfold DFA.act
    simp only [hh]
  have hb : A.act Y (h++u) = A.act Y (h'++u') := by
    simp only [DFA.act, DFA.evalFrom_of_append, hh, hu]
  simp only [fee, array, arrayLaw, DFA.evalFrom_of_append, ha, hb, hh, hu]

theorem fee_game (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (R : Draw ι) (K : ℕ) :
    ∃ L U : Draw ι, (∀ i, (L.word i).length ≤ K) ∧ (∀ j, (U.word j).length ≤ n) ∧
      ∀ (h u : List ι), h.length ≤ K → u.length ≤ n →
        L.law.mean (fun i => fee A Y R (L.word i) u) ≤
          U.law.mean (fun j => fee A Y R h (U.word j)) := by
  obtain ⟨Ξ, hΞ, heΞ, H, hH, hrep⟩ := exists_short_menu A K
  obtain ⟨I, hI, heI, U, hU, urep⟩ := exists_short_menu A n
  obtain ⟨p, q, hgame⟩ := Phase.finite_minimax (fun i j => fee A Y R (H i) (U j))
  refine ⟨⟨Ξ,hΞ,p,H⟩,⟨I,hI,q,U⟩,hH,hU,?_⟩
  intro h u hh hu
  obtain ⟨i, hi⟩ := hrep h hh
  obtain ⟨j, hj⟩ := urep u hu
  have e₁ (a : Ξ) := fee_congr (A := A) Y R (h := H a) (h' := H a) (fun _ => rfl) hj
  have e₂ (b : I) := fee_congr (A := A) Y R hi (u := U b) (u' := U b) (fun _ => rfl)
  change p.mean (fun i => fee A Y R (H i) u) ≤ q.mean (fun j => fee A Y R h (U j))
  simp_rw [e₁,e₂]
  exact hgame i j

def update (U R : Draw ι) : Draw ι where
  Ω := (Bool × U.Ω) × R.Ω
  finite := inferInstance
  law := (FiniteLaw.fairCoin.prod U.law).prod R.law
  word := lazyWords U.word R.word

theorem update_array (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (U R : Draw ι) (h : List ι) :
    array A Y (update U R) h =
      (FiniteLaw.fairCoin.prod U.law).mixture (FiniteLaw.coinChoice (array A Y R h)
        (fun j => array A Y R (h ++ U.word j))) :=
  array_lazy A Y R.law R.word U.law U.word h []

theorem update_gain {U : Draw ι} {h : List ι} {r : ℝ}
    (he : 0 ≤ ε) (he' : ε ≤ 1)
    (ha : r ≤ (array A Y R h).entropy + (A.act Y h).card)
    (hb : ∀ j, r ≤ (array A Y R (h ++ U.word j)).entropy + (A.act Y (h ++ U.word j)).card)
    (hf : ε ≤ U.law.mean fun j => fee A Y R h (U.word j)) :
    r + ε^2 / 16 ≤ (array A Y (update U R) h).entropy + (A.act Y h).card := by
  have hd := U.law.le_mean hb
  rw [FiniteLaw.mean_add] at hd
  have ht := lazy_drift U.law (array A Y R h)
    (fun j => array A Y R (h ++ U.word j)) (ε/4) (by positivity)
  rw [← update_array] at ht
  have hl : U.law.mean (fun j => ((A.act Y (h ++ U.word j)).card:ℝ)) ≤
      (A.act Y h).card := by
    apply U.law.mean_le
    intro j
    rw [A.act_append]
    exact Nat.cast_le.mpr (A.card_act_le _ _)
  simp only [fee,FiniteLaw.mean_add,FiniteLaw.mean_sub,FiniteLaw.mean_const] at hf
  linarith only [ha,hd,ht,mul_le_mul_of_nonneg_left hf he,
    mul_nonneg (sub_nonneg.mpr (show ε ≤ 4 by linarith only [he'])) (sub_nonneg.mpr hl)]

end Cerny.Marker

