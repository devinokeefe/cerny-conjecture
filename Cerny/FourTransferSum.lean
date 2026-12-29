module

public import Cerny.FourTransferInput

/-! # Coupling (71). Summing the stopped product on prescribed pairs -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat

universe u v

variable {n T C k L r : ℕ} {ι : Type u} {σ : Type v} {A : DFA ι (Fin n)}
    {b : List ι} {α Q E F : ℝ}

private theorem transfer_mean_sum (U : Draw ι) (S : Finset σ) (f : σ → List ι → ℝ) (α : ℝ) :
    α * ∑ i ∈ S, U.mean (f i) = U.mean (fun v => α * ∑ i ∈ S, f i v) := by
  unfold Draw.mean
  rw [FiniteLaw.mul_mean, U.law.mean_sum S (fun i j => f i (U.word j))]

theorem transfer_contradiction (S : Finset σ) (x y : σ → Fin n)
    (hr : r ≤ S.card) (hα : 0 < α) (hk : k ≤ n*C)
    (hpair : Short.PairChoice A b (n^2) L) (hL : k*L ≤ n^2) (ht : k*L ≤ T)
    (ha : ∀ v : List ι, v.length ≤ T →
      α*S.card-Q-2*F ≤ α * ∑ i ∈ S, Short.apart A (x i) (y i) v)
    (hs : ∀ v : List ι, v.length ≤ T →
      α * ∑ i ∈ S, Short.seen A b (x i) (y i) v ≤ Q+2*E)
    (hh : ∀ v : List ι, v.length ≤ T →
      α * ∑ i ∈ S, Short.heavy A b C (x i) v ≤ Q+n/(C:ℝ))
    (hgap : 8*(n:ℝ)*C*(Q+2*E)+k*(2*Q+2*E+n/(C:ℝ)) < k*(α*r-Q-2*F)) :
    False := by
  obtain ⟨U,P,hu,hp,hbal⟩ := Short.product hpair hk hL
  have hap : α*(r:ℝ)-Q-2*F ≤ α * ∑ i ∈ S, U.mean (Short.apart A (x i) (y i)) := by
    rw [transfer_mean_sum U S (fun i => Short.apart A (x i) (y i))]
    apply U.law.le_mean
    intro j
    have h₀ : α*r ≤ α*S.card := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hr) hα.le
    linarith only [h₀, ha (U.word j) ((hu j).trans ht)]
  have hse : α * ∑ i ∈ S, U.mean (Short.seen A b (x i) (y i)) ≤ Q+2*E := by
    rw [transfer_mean_sum U S (fun i => Short.seen A b (x i) (y i))]
    exact U.law.mean_le fun j => hs _ ((hu j).trans ht)
  have hch : α * ∑ i ∈ S, P.mean (Short.charge A b C (x i) (y i)) ≤
      2*Q+2*E+n/(C:ℝ) := by
    rw [transfer_mean_sum P S (fun i => Short.charge A b C (x i) (y i))]
    apply P.law.mean_le
    intro j
    dsimp only [Short.charge]
    rw [sum_add_distrib, mul_add]
    have hj := (hp j).trans ht
    linarith only [hs _ hj, hh _ hj]
  have hsum := sum_le_sum (s := S) (fun i _ => hbal (x i) (y i))
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum] at hsum
  have hk' : 0 ≤ (k:ℝ) := Nat.cast_nonneg _
  have hc : 0 ≤ 8*(n:ℝ)*C := by positivity
  linarith only [mul_le_mul_of_nonneg_left hsum hα.le, hgap,
    mul_le_mul_of_nonneg_left hap hk', mul_le_mul_of_nonneg_left hse hc,
    mul_le_mul_of_nonneg_left hch hk']

end Cerny.Four
