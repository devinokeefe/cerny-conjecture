module

public import Cerny.RecordsFourRefresh
public import Cerny.PulseSetup
public import Cerny.CaseALargeSupport

/-!
# Uniform choice of the number of fresh cuts

The cost exponent and the single-step loss exponent are kept apart.
Neither the duration nor the loss bound must be positive.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

open Filter
open scoped Topology

variable {S : Sequence.{u}} {ξ η : ℝ}

theorem refresh_bound {N m D : ℝ} (hn : 1 ≤ N) (hm : 0 < m)
    (hρ : 0 ≤ ρ) (hs : ξ ≤ 1/4)
    (hd : D * N^ξ ≤ m) (hr : ρ * N^4 ≤ 1) (hl : 2003 ≤ N^(ξ/2)) :
    N^(ξ/2) * (ρ + 2002*D/m) ≤ 1 := by
  let a := N^(ξ/2)
  have ha : 0 < a := lt_of_lt_of_le (by norm_num) hl
  have hsq : a*a = N^ξ := by
    rw [show a = N^(ξ/2) by rfl, ← Real.rpow_add (zero_lt_one.trans_le hn), add_halves]
  have hr' : ρ * N^ξ ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hρ) hr
    have h := Real.rpow_le_rpow_of_exponent_le hn (show ξ ≤ ((4:ℕ):ℝ) by norm_num; linarith)
    rwa [Real.rpow_natCast] at h
  have hd' : (D/m) * N^ξ ≤ 1 := by
    rw [div_mul_eq_mul_div,div_le_one hm]
    exact hd
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc, hsq, mul_one]
  change (2003:ℝ) ≤ a at hl
  rw [mul_div_assoc]
  linarith only [hd',hr',hl]

theorem eventually_refresh (S : Sequence.{u}) (hξ : 0 < ξ) (hs : ξ ≤ 1/4) :
    ∃ t : ℕ, ∀ᶠ i in atTop,
      ∀ (X : Finset (Fin (S.n i))) (G : Draw (S.Letter i)) (B d : ℕ) (ρ : ℝ),
      Route (S.A i) X G B d ρ → d * (S.n i:ℝ)^ξ ≤ X.card → ρ * (S.n i:ℝ)^4 ≤ 1 →
      ∃ w U, Short (S.A i) X (t*B) (t*d) w ∧ Refresh (S.A i) X U w (B+t*B) ρ ∧
        (∀ b, (∀ j, ∃ q, G.word j = q ++ b) → ∀ j, ∃ q, U.word j = q ++ b) ∧
        ∀ Z, (∀ j, (S.A i).act Z (G.word j) ⊆ X) → ∀ j, (S.A i).act Z (U.word j) ⊆ X := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/ξ)
  have hk' : 0 < k := Nat.cast_pos.mp ((by positivity : (0:ℝ)<4/ξ).trans hk)
  rw [div_lt_iff₀ hξ] at hk
  let t := 2000*k
  refine ⟨t, ?_⟩
  filter_upwards [Pulse.eventually_power S (half_pos hξ) 2003,
    S.size_tendsto.eventually (eventually_gt_atTop ((2:ℝ)^t))] with i hi hi'
  intro X G B d ρ g hd hr
  have h1 := S.real_size_one i
  have hn := S.real_size_pos i
  have hh : (2:ℝ)^t * (S.n i:ℝ) < ((S.n i:ℝ)^(ξ/2))^k := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hi' hn)
    rw [← sq, ← Real.rpow_mul_natCast hn.le]
    simpa only [Real.rpow_natCast] using
      Real.rpow_le_rpow_of_exponent_le h1
        (show ((2:ℕ):ℝ) ≤ ξ/2*(k:ℝ) by norm_num; linarith only [hk])
  exact refresh g (le_trans (by norm_num) hi)
    (refresh_bound h1 g.positive g.nonneg hs hd hr hi)
    (by unfold t; positivity) hh le_rfl

end Cerny.Four

