module

public import Cerny.RecordsStopBill

/-!
# Low ordered count. The finite physical mixer before amplification
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {r δ : ℝ} {Z : ℕ}

theorem Scale.insertion (s : Scale n r) (hl : (L:ℝ) ≤ n*r)
    (hz : n^2 ≤ Z) (hpair : PairChoice A b (n^2) L)
    (hcount : Real.log ((A.orderedReturns b Z).card:ℝ) ≤ n/r^40)
    (hloss : ∀ v : List ι, v.length ≤ Z →
      (↑(A.rank b - (A.act (A.fullImage b) (v ++ b)).card):ℝ) ≤ n/r^40) :
    ∃ U : Draw ι, Through U (batches n r 8 * L) ∧
      Insertion A (A.fullImage b) U (batches n r 2 * n) n (1/r) := by
  have hs := s.time_le hl
  obtain ⟨U,P,hu,hp,hb⟩ := product hpair s.slots ((Nat.le_add_left _ _).trans hs)
  have hr := s.rp
  have h := hb.cap hu hp (s.pos 8 (by decide)) s.slots (by positivity)
    s.probe_fit (hs.trans hz) hloss
  exact ⟨U,hu,h.insertion le_rfl (by positivity) (s.fit hcount le_rfl)⟩

theorem Scale.mixer (s : Scale n r) (hl : (L:ℝ) ≤ n*r)
    (hz : n^2 ≤ Z) (hpair : PairChoice A b (n^2) L)
    (hcount : Real.log ((A.orderedReturns b Z).card:ℝ) ≤ n/r^40)
    (hloss : ∀ v : List ι, v.length ≤ Z →
      (↑(A.rank b - (A.act (A.fullImage b) (v ++ b)).card):ℝ) ≤ n/r^40)
    (hc : A.StronglyConnected) (hδ : 0 < δ)
    (hd : δ*n + n/r^40 ≤ (A.rank b : ℝ)) :
    HasMixer A (batches n r 2*n + batches n r 8*L) (2 * (1/r) / δ) := by
  obtain ⟨P,hp,hi⟩ := s.insertion hl hz hpair hcount hloss
  apply hi.mixer hp hc hδ
  intro v hv
  have hv' := hv.trans ((Nat.le_add_right _ _).trans ((s.time_le hl).trans hz))
  have hv'' := hloss v hv'
  rw [DFA.rank, Nat.cast_sub (A.card_act_le _ _),DFA.act_append] at hv''
  rw [DFA.rank,DFA.fullImage_append]
  unfold DFA.rank at hd
  have h' := Nat.cast_le (α:=ℝ) |>.mpr (A.card_act_le (A.act (A.fullImage b) v) b)
  linarith only [hv'',hd,h']

theorem Scale.amplify {j : ℕ} {σ : ℝ} (s : Scale n ((n:ℝ)^σ))
    (hl : (L:ℝ) ≤ n*(n:ℝ)^σ)
    (h : HasMixer A (batches n ((n:ℝ)^σ) 2*n + batches n ((n:ℝ)^σ) 8*L)
        (2 * (1/(n:ℝ)^σ) / δ))
    (hj : 0 < j) (hδ : 0 < δ) (hs : 12 ≤ σ*j)
    (hb : 4*(j:ℝ) ≤ (n:ℝ)^σ) (hg : 4 ≤ (n:ℝ)^σ * δ^2) :
    HasMixer A (powerBudget n (2-σ)) ((n:ℝ)^(-12:ℝ)) := by
  have hp := s.rp
  have hn := s.np
  apply (h.pow (k:=2*j) (by omega)).mono
  · apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Real.rpow_sub hn,Real.rpow_two]
    apply (mul_le_mul_of_nonneg_left (s.hours hl) (by positivity :
      (0:ℝ) ≤ 2*j)).trans
    field_simp
    linarith only [hb]
  · rw [pow_mul]
    have h₁ : (2 * (1/(n:ℝ)^σ) / δ)^2 ≤ 1/(n:ℝ)^σ := by
      field_simp
      nlinarith only [hg]
    apply (pow_le_pow_left₀ (sq_nonneg _) h₁ j).trans
    rw [one_div,inv_pow,← Real.rpow_mul_natCast hn.le,← Real.rpow_neg hn.le]
    exact Real.rpow_le_rpow_of_exponent_le s.n1 (neg_le_neg hs)

end Cerny.Short
