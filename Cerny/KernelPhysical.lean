module

public import Cerny.KernelOmission
public import Cerny.RecordsFullResult

/-!
# Evaluations. The two physical horizons

The shorter horizon produces a prescribed loss larger than the mixer
loss. The longer horizon bounds the losses after the fresh mixer.
-/

@[expose] public section
noncomputable section

namespace Cerny.Kernel

open Finset Stat Rowan
open scoped Classical

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z T : Finset (Fin n)} {w v b a D : List ι}
    {x y z : Fin n} {r : Fin n → ℝ} {M : ℕ}

open Scale Real

variable {Ω : Type} [Fintype Ω] {p : FiniteLaw Ω} {W : Ω → List ι}
    {H H' B d d' d₀ : ℕ} {α δ : ℝ}

def after (p : FiniteLaw Ω) (W : Ω → List ι) (b : List ι) : Draw ι :=
  ⟨Ω,inferInstance,p,fun i => W i ++ b⟩

theorem route (f : FullInput A b H B d d₀ α δ p W) :
    Route A (A.fullImage b) (after p W b) B d₀ ((n:ℝ)^(-12:ℝ)) where
  nonempty := A.fullImage_nonempty b
  returns _ := (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _)
  room i := by change (W i ++ b).length ≤ B; rw [List.length_append]; exact f.cost i
  loss i := by
    change (A.fullImage b).card - (A.act (A.fullImage b) (W i ++ b)).card ≤ d₀
    rw [← DFA.fullImage_append]
    exact f.early i
  mix := f.mixer.suffix b

theorem large_step (f : FullInput A b H B d d₀ α δ p W)
    (hn : 1 ≤ (n:ℝ)) (hδ : 0 < δ) : 8*d₀ < d := by
  have hp := zero_lt_one.trans_le hn
  have hd := (show 0 < (n:ℝ)^δ by positivity).trans_le f.lower
  have h : 10*(d₀:ℝ) ≤ d := f.relative.trans (mul_le_of_le_one_left hd.le
    (rpow_le_one_of_one_le_of_nonpos hn (neg_nonpos.mpr hδ.le)))
  exact_mod_cast (show 8*(d₀:ℝ) < d by linarith only [hd,h])

theorem physical_small (f : FullInput A b H B (A.activeLoss b (2*H)) d₀ α δ p W)
    (f' : FullInput A b H' B d' d₀ α δ p W)
    (hn : 1 ≤ (n:ℝ)) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (ht : 5*H ≤ 2*H') (hρ : (n:ℝ)^(-12:ℝ) ≤ 1/8)
    (ha : 12*(n:ℝ)^(1-δ) < (active A (A.fullImage b) D).card)
    (hm : 12*(n:ℝ)^(1-δ) ≤ M) :
    ((A.fullImage b).card:ℝ)/4 ≤
      (Marker.small (A.fullImage b) (eval A (A.fullImage b) D) M).card := by
  have g := route f
  have hl := large_step f hn hδ
  have he : (d₀:ℝ) ≤ (n:ℝ)^(1-δ) := (Nat.cast_le.mpr (by omega)).trans f.upper
  have h₁ : (A.fullImage b).card * (n:ℝ)^(-12:ℝ) ≤ (n:ℝ)^(1-δ) := by
    have hc : ((A.fullImage b).card:ℝ) ≤ n :=
      Nat.cast_le.mpr ((card_le_univ _).trans_eq (Fintype.card_fin _))
    apply (mul_le_mul_of_nonneg_right hc (by positivity)).trans
    rw [mul_comm,← rpow_add_one (zero_lt_one.trans_le hn).ne']
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hδ'])
  have hv : ((A.fullImage b \ active A (A.fullImage b) D).card:ℝ) ≤
      2*((A.fullImage b).card * (n:ℝ)^(-12:ℝ) + 4*d₀) := by
    apply (g.null_alternative D).resolve_left
    change ¬ ((active A (A.fullImage b) D).card:ℝ) ≤ _
    linarith only [he,h₁,ha,Nat.cast_nonneg (α:=ℝ) d₀]
  obtain ⟨i⟩ := p.exists_sample
  have hb : b.length ≤ 2*H := by
    have := f.cost i
    have := f.room
    omega
  obtain ⟨v,hv',heq⟩ := A.activeLoss_realized hb
  have hd : 8*d₀ < (A.fullImage b).card - (A.act (A.fullImage b) (v ++ b)).card := by
    rw [← heq] at hl
    exact hl
  apply many_small g ((A.act_subset_fullImage _ _).trans (A.fullImage_append_subset v b)) hρ hd
  intro j
  have hlen := (g.room j).trans f.room
  have hu := f'.loss ((v ++ b) ++ (after p W b).word j) (by rw [List.length_append]; omega)
  apply (Nat.add_le_add le_rfl (Nat.mul_le_mul_left 2 hu)).trans
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hv,he,h₁,hm,f'.upper]

end Cerny.Kernel
