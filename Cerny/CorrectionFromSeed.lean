module

public import Cerny.CorrectionSeed
public import Cerny.CorrectionExtensionUnits

/-!
# Case B, Parts 7–8. Exact contradiction from the joint seed

Only the specific terminal extensions require a loss bound.
The protected set for the shorter histories comes from the seed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Chart.Seed

open Margin

universe u

variable {s α e ξ θ₀ θ p E : ℝ} {N n K : ℕ}
    {ι : Type u} {Ω : Type} [Fintype Ω] {A : DFA ι (Fin n)} {w : List ι}
    {d : FiniteLaw Ω} {W : Ω → List ι}
    (q : Seed A (A.fullImage w) d W α θ₀ θ e ξ p E)

/-- B8.4.20. A common chart, including the localized price comparison,
contradicts synchronization. -/
theorem contradiction (z : Ledger s α e ξ θ₀ N n K)
    (hstrong : A.StronglyConnected) (hsync : A.Synchronizing) (hd : α * n ≤ A.rank w)
    (hθ : θ₀ ≤ θ) (hp : 0 ≤ p) (hc : p * protectionBudget n θ₀ < 1) (hE : Up s 1 E)
    (hloss : ∀ v : List ι, v.length ≤ q.physical.L → ∀ i,
      (A.rank w : ℝ) - A.rank (w ++ (v ++ W i ++ q.terminal.ℓ)) ≤
        p * (v ++ W i ++ q.terminal.ℓ).length) : False := by
  have b := z.base
  have a := z.density
  have hn := b.large
  have hK := a.sup b
  have hk := a.cap b (Nat.cast_nonneg _) q.physical.upper
  have hH := hK.mul hk
  have hr := a.rank b hd
  have hδ := Up.power b.two (-1000)
  have hD : Up s (N - 999) (rounded s (N-1000)) :=
    (rounded_up b.two (N - 1000) (by omega)).mono (by omega)
  have hL := b.horizon z.stable q.physical.margin
  have hl : 5 * q.physical.B ≤ q.physical.L :=
    (Nat.le_mul_of_pos_left _ (by omega : 0 < (rounded s 5)^2 + 2)).trans hL
  have hratio : (q.physical.k : ℝ) * A.rank w - q.physical.X.card ≤
      n * (n:ℝ)^(-e) := by
    rw [Real.rpow_neg (Nat.cast_nonneg n), ← div_eq_mul_inv]
    exact (le_abs_self _).trans q.physical.ratio
  have hu := mul_le_mul_of_nonneg_left
    ((le_div_iff₀ a.pos).mpr q.physical.upper) (Nat.cast_nonneg (α := ℝ) K)
  have hacc := b.accumulated hH.nonneg hu z.constant
  obtain ⟨χ, hχ, he, hret⟩ := q.retained z hE hd
  have bf : Base s N (Fintype.card (Fin n)) := by simpa only [Fintype.card_fin] using b
  have hb := bf.kernel hχ he hk hH hδ z.change (Finset.card_le_univ q.physical.X)
    (by simpa only [Fintype.card_fin] using hratio)
  have hj := bf.code hχ hδ z.sparse hH hD hacc
  have hext := bf.extension hχ hk hH hK hδ z.sparse (z.insertion θ hθ) hr z.width hD hL
    (F := insertionBudget n θ) (by simpa only [Fintype.card_fin] using q.route)
  have hs : SparseLaw A d W K ((n:ℝ) ^ (-(ξ / 4))) :=
    fun x y S hS => q.sparse x y S (fun u => (hS u).trans z.cap)
  have hm := q.masks hp hc (by simpa using hE.bound) hloss K
  obtain ⟨Ξ, _, π, H, Γ, _, g, G, hlen, hins⟩ := q.insertion
  have hprob := q.physical.return_prob (A.fullImage_nonempty w) q.protected_set q.short q.mixer
  exact contradiction_of_physical_local hstrong hsync q.protection q.terminal.retained_size
    q.mixer_length hm hs hret π H g G d (fun i => W i ++ q.physical.a)
    (q.lengths g hlen) (fun i => A.fullImage_append_subset _ _) (q.loss z)
    (fun v hv => q.physical.cap v (by omega))
    (fun v hv => q.risk _ q.terminal.retained_test v (by omega))
    (fun x y => (hprob x y).trans (b.atom hr z.mixing))
    hins q.fans hb hj hext

end Cerny.Chart.Seed
