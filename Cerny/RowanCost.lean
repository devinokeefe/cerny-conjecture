module

public import Cerny.RowanCharge

/-!
# Rowan (8). The finite inequality between two levels
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Floor

open Stat Finset Real

variable {ι : Type*} {n C N : ℕ} {A : DFA ι (Fin n)}
    {Y U : Finset (Fin n)} {G : Draw ι} {p : Fin n → ℝ}
    {c D ρ B u v a s e E L₀ L₁ b price σ : ℝ}

theorem time_inequality (f : Floor A Y U G p C c D ρ)
    (z : Coding A p Y C B u E L₀ L₁)
    (hx : Excess A p C b price σ)
    (hn : 1 ≤ (n : ℝ)) (hN : 0 < N) (hρ : 0 ≤ ρ) (hB : 0 < B)
    (hu : u ≤ v) (hu' : 1 / (n : ℝ) ≤ u)
    (hb : b ≤ B) (hp : 0 ≤ price) (hE : 0 ≤ E) (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁)
    (ha : 0 ≤ a) (hs : 0 ≤ s) (he : e ≤ 1) (he' : 4 * e ≤ s)
    (hgain : 4 * a * (B^2 + B + 1) ≤ s)
    (hmotion : s ≤ c * v - D * (B / Y.card + ρ))
    (herr : B * u + N * ((Y.card : ℝ) * ρ) ≤ e)
    (hmiss : (E + D) / Y.card + ρ ≤ 1 / 8) :
    a*s/4 * (3/4 * time A p G B v N - (1 + 4*log (n+1 : ℝ))) ≤
      (L₀ + L₁ * time A p G B u N) +
        (log 2 + time A p G B u N / N * (n * log (n+1 : ℝ))) +
        (2 * log n * (price * ((C : ℝ) * (1 + time A p G B u N)) + σ) + 1) := by
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨H, _, hH, hr⟩ := f.recorded z hn' hN hB hu' hE h₀ h₁
  have hv : 0 ≤ v := le_trans (by positivity) (hu'.trans hu)
  have hbad : ((H.card : ℝ) + D) / Y.card + ρ ≤ 1/8 :=
    le_trans (add_le_add (div_le_div_of_nonneg_right
      (add_le_add hH le_rfl) (Nat.cast_nonneg _)) le_rfl) hmiss
  apply (f.information_lower hn' hρ hB.le hu hv ha hs he he' hgain hmotion herr hbad hr).trans
  exact add_le_add le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (stopped_excess A p G B u f.room hb hp hx N)
      (mul_nonneg (by norm_num) (log_nonneg hn))) le_rfl)

end Cerny.Rowan.Floor
