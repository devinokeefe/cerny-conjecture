module

public import Cerny.CorrectionSpeed
public import Cerny.CorrectionMask

/-!
# S2. The statistical integer is at least two

If every label of a rapidly selected image had inclusion probability
at least three quarters, the charged heavy-fibre bound with j equal to
one would forbid the rank loss furnished by the local price estimate.
-/

@[expose] public section
noncomputable section

namespace Cerny.Scale

open Filter Sparse

universe u

theorem integer_lower {ζ β h P : ℝ} (hζ : 0 < ζ) (hβ : 0 < β) (hh : 2 < h) (hh' : h < 3)
    (hp : 0 ≤ P) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n)),
      A.StronglyConnected → A.Synchronizing → A.LargeCongruences β →
      ζ * (n:ℝ)^3 ≤ A.resetThreshold →
      ∀ z : List ι, z.length ≤ powerBudget n (2+γ) →
      ∀ (Ω : Type) [Fintype Ω] (t : FiniteLaw Ω) (T : Ω → Finset (Fin n)),
        (∀ x ∈ A.fullImage z, 3/4 ≤ t.prob (fun i => x ∈ T i)) →
        (∀ v : List ι, 4 * v.length ≤ powerBudget n h →
          loss A t T v ≤ 2 * (P / (n : ℝ)^2) * v.length) → False := by
  obtain ⟨γ, hγ, hu⟩ := fast_loss.{u} (C := 8 * P) hζ hβ hh hh' (by positivity)
  refine ⟨γ, hγ, ?_⟩
  filter_upwards [hu] with n hn
  intro ι _ A hcon hsyn hlarge hreset z hz Ω _ t T hsingle hloss
  obtain ⟨v, hv, hcost⟩ := hn ι A hcon hsyn hlarge hreset
  have hev : Evidence (A.fullImage z) t T (3/4) 0 n := by
    refine ⟨hsingle, fun x _ => Nat.cast_le.mpr ?_⟩
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hhvy := hev.heavy_le A 1 v
  norm_num at hhvy
  have hdrop : (A.rank z : ℝ) - A.rank (z ++ v) ≤
      (heavy A (A.fullImage z) 1 v).card := by
    rw [DFA.rank, DFA.rank, DFA.fullImage_append]
    have hm := heavy_one A (A.fullImage z) v
    have hu := A.card_act_le (A.fullImage z) v
    have hreal := Nat.cast_le (α := ℝ) |>.mpr hm
    rw [Nat.cast_sub hu] at hreal
    exact hreal
  have h0 := hcost z hz
  simp only [div_eq_mul_inv] at h0
  have h1 := hloss v hv
  simp only [div_eq_mul_inv] at h1
  linarith only [h0, h1, hdrop, hhvy]

end Cerny.Scale
