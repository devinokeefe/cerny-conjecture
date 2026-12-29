module

public import Cerny.PhaseRowanBill

/-!
# Rowan. A common reliable prefix distribution
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan.ClipGame

open scoped Classical

universe u v

variable {ι : Type u} [Finite ι] {Λ : Type v} [Fintype Λ] {n B : ℕ}
    {G : ClipGame ι Λ n} {δ E α : ℝ}

/-- The orbit basis can depend on the final annihilator. It must be
chosen before selecting the suffix and independent mixer draw. -/
def Passes (G : ClipGame ι Λ n) (B : ℕ) (δ : ℝ)
    (U : List ι → Λ → Finset (Fin n)) {a : ℕ} (q : FiniteLaw (Words ι a)) : Prop :=
  ∀ S : Finset (List ι), S.card ≤ n → (∀ g ∈ S, g.length ≤ n) →
    ∃ h : List ι, h.length ≤ B ∧ ∃ i : Λ, ∃ x ∈ U h i, ∀ g ∈ S,
      q.mean (fun z => G.cost (z.val ++ (g ++ h)) i x) ≤ 2 * δ

/-- R1.4. One law gives reliable columns for every short basis.
The prefix law is fixed before the basis. -/
theorem exists_pass (G : ClipGame ι Λ n) (hn : 0 < n) (hB : n ≤ B)
    (hδ : 0 ≤ δ) (hE : G.Bounded E B) (he : 0 ≤ E)
    (hgap : E + n * (E / (↑(B / n) : ℝ)) < α * n * δ)
    (U : List ι → Λ → Finset (Fin n))
    (hu : ∀ h : List ι, h.length ≤ B → ∀ i,
      U h i ⊆ G.T ∧ α * n ≤ ((U h i).card : ℝ)) :
    ∃ a : ℕ, a ≤ B ∧ ∃ q : FiniteLaw (Words ι a), G.Passes B δ U q := by
  obtain ⟨a, b, a', b', hB', ha, hb, z, w, hsmall⟩ := G.small_step hn hB hδ hE
  refine ⟨a, by omega, z.first, ?_⟩
  intro S hcard hS
  have htotal := z.bill_total w S ha hb hS
  have hc : (S.card : ℝ) * (w.value - z.value) ≤ n * (E / (↑(B/n) : ℝ)) :=
    (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity))
  have hlt := (htotal.trans (add_le_add (w.bound hE (by omega)) hc)).trans_lt hgap
  obtain ⟨u, hv⟩ := w.last.exists_le_mean (fun u =>
    G.law.mean (fun i => ∑ x ∈ G.T, z.bill S u i x))
  obtain ⟨i, hi⟩ := G.law.exists_le_mean (fun i => ∑ x ∈ G.T, z.bill S u i x)
  have hlen : u.1.val.length ≤ B := u.1.property.trans (by omega)
  obtain ⟨hsub, hsize⟩ := hu u.1.val hlen i
  refine ⟨u.1.val, hlen, i, ?_⟩
  by_contra! hfail
  apply (not_le_of_gt (hi.trans_lt (hv.trans_lt hlt)))
  apply (mul_le_mul_of_nonneg_right hsize hδ).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun x _ _ => z.bill_nonneg hδ S u i x))
  apply Finset.sum_le_sum
  intro x hx
  obtain ⟨g, hg, he⟩ := hfail x hx
  exact z.bill_pays hδ S u i x g hg he

end Cerny.Rowan.ClipGame
