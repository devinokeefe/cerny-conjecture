module

public import Cerny.PhaseDiffuseCost

/-!
# G14. Almost every label has many nearby rows

The two marginals of the family of pairs are injective. Its size only
needs to be close to linear on a logarithmic scale.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset Stat

variable {n D L H B : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y X : Finset (Fin n)}
    {M : Fin n → Fin n → ℝ} {t E ρ ε : ℝ} {G : Draw ι}
    {v : List ι} {π σ : Equiv.Perm (Fin n)}

theorem charge_sum (hp : Completion A Y v π D) (hm : dist M (twist M π) ≤ E)
    (ht : 0 < t) (hx : X ⊆ Y) (hs : ∀ x ∈ X,
      σ x ∈ Y ∧ x ≠ σ x ∧ rowDist M x (σ x) < t) (L : ℕ) :
    (X.card : ℝ) ≤
      (∑ x ∈ X, flag (A.evalFrom x v ∈ Y \ small Y M t L)) +
      (∑ x ∈ X, flag (hit A Y v M t L x (σ x))) + 2 * (D + E/t) := by
  let c := charge A Y v π M t
  have h₁ : ∑ x ∈ X, c x ≤ D + E/t :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ X)
      (fun x _ _ => charge_nonneg ht x)).trans (charge_bound hp hm ht)
  have h₂ : ∑ x ∈ X, c (σ x) ≤ D + E/t := by
    rw [← sum_image σ.injective.injOn]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun x _ _ => charge_nonneg ht x)).trans (charge_bound hp hm ht)
  have hh := sum_le_sum (s := X) (fun x h =>
    charge_pair hp ht (hx h) (hs x h).1 (hs x h).2.1 (hs x h).2.2 L)
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_add_distrib] at hh
  unfold c at h₁ h₂
  linarith only [h₁, h₂, hh]

theorem many_large (p : Nearby Y M t B) (i : Invariant A Y D H M E)
    (g : Rowan.Route A Y G H D ρ) (h : Rowan.thinOn A Y G L ε)
    (ht : 0 < t) (hb : 0 < B) (he : 0 ≤ E) (hε : 0 ≤ ε) :
    ((small Y M t L).card : ℝ) ≤
      (n:ℝ) * (ρ + ε + 2 * (D + E/t) / B) + 2 * D := by
  obtain ⟨X, hx, hh, σ, hs⟩ := p
  let W := small Y M t L
  let f := fun x j => flag (A.evalFrom x (G.word j) ∈ Y \ W)
  let l := fun x j => flag (hit A Y (G.word j) M t L x (σ x))
  have hu (j : G.Ω) : (X.card : ℝ) ≤ (∑ x ∈ X, f x j) + (∑ x ∈ X, l x j) +
      2 * (D + E/t) := by
    obtain ⟨π, hp⟩ := complete (g.returns j) (g.loss j)
    exact charge_sum hp (i _ (g.room j) _ hp) ht hx hs L
  have hsum := G.law.le_mean hu
  rw [FiniteLaw.mean_add, FiniteLaw.mean_add, FiniteLaw.mean_const,
    G.law.mean_sum X f, G.law.mean_sum X l] at hsum
  have ht₁ : ∑ x ∈ X, G.law.mean (f x) ≤
      X.card * (ρ + (2*D + ((Y \ W).card : ℝ))/Y.card) := by
    apply (sum_le_sum (s := X) fun x _ => g.test x (Y \ W)).trans_eq
    rw [sum_const, nsmul_eq_mul]
  have ht₂ : ∑ x ∈ X, G.law.mean (l x) ≤ X.card * ε := by
    apply (sum_le_sum (s := X) fun x hx' =>
      h x (hx hx') _ (hs x hx').1 (tests Y M t L) (fun _ => tests_bound _)).trans_eq
    rw [sum_const, nsmul_eq_mul]
  have hf : W ⊆ Y := filter_subset _ _
  rw [card_sdiff_of_subset hf, Nat.cast_sub (card_le_card hf)] at ht₁
  have hb' : 0 < (B:ℝ) := Nat.cast_pos.mpr hb
  have hX : (B:ℝ) ≤ X.card := Nat.cast_le.mpr hh
  have ha : 2 * (D + E/t) ≤ (X.card:ℝ) * (2 * (D + E/t) / B) := by
    calc
      _ = (B:ℝ) * (2 * (D + E/t) / B) := (mul_div_cancel₀ _ hb'.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hX (by positivity)
  have hp : 1 ≤ ρ + ε + 2 * (D + E/t) / B +
      (2 * D + ((Y.card : ℝ) - W.card)) / Y.card := by
    apply le_of_mul_le_mul_left _ (hb'.trans_le hX)
    linarith only [hsum, ht₁, ht₂, ha]
  let C := ρ + ε + 2 * (D + E/t) / B
  have hC : 0 ≤ C := add_nonneg (add_nonneg g.nonneg hε) (by positivity)
  have hw : (W.card : ℝ) ≤ Y.card * C + 2 * D := by
    have haux : 1 - C ≤ (2 * D + ((Y.card : ℝ) - W.card)) / Y.card := by
      unfold C
      linarith only [hp]
    linarith only [(le_div_iff₀ g.positive).mp haux]
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (by simpa using card_le_univ Y : Y.card ≤ n)) hC) le_rfl)

end Cerny.Diffuse
