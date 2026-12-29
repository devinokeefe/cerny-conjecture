module

public import Cerny.FanSparseLimit
public import Cerny.Chart

/-!
# Case B, Part 6. A common sparse mixer and physical chart

The same word law simultaneously supplies one-state mixing, sparse
distinct-pair tests and the physical chart. The two exponents are
chosen before the price and before θ. The insertion law is separate.
-/

@[expose] public section
noncomputable section

open Filter

namespace Cerny.Chart

universe u

/-- The output of Parts 5 and 6.1–6.3 at one input size. -/
structure Seed {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω] (A : DFA ι (Fin n))
    (R : Finset (Fin n)) (d : FiniteLaw Ω) (W : Ω → List ι)
    (α θ₀ θ e ξ p E : ℝ) where
  physical : Physical A R d W α (α / 100) (mixerBudget n θ)
    (protectionBudget n θ₀) ((n : ℝ) ^ e) (n / (n : ℝ) ^ e)
  terminal : Terminal A R d W (α / 100) p E
  risk : ∀ Y : Finset (Fin n),
    (∀ y ∈ Y, A.pushRow terminal.ℓ (meanCounts A R d W) y ≤ 1 + α / 100) →
    ∀ u : List ι, u.length ≤ 5 * physical.L →
    d.prob (fun i => ∃ y ∈ Y, physical.k <
      ∑ x ∈ fibre A terminal.ℓ y, counts A physical.X (u ++ W i) x) ≤ (n : ℝ) ^ (-e)
  insertion : WholeInsertion A (mapBudget n θ) (insertionBudget n θ)
    ((n : ℝ) ^ (-(θ / 16)))
  protected_set : A.Protected R (protectionBudget n θ₀)
  short : ∀ i, (W i).length ≤ 2 * mixerBudget n θ
  mixer : Mixer A d W ((n : ℝ)^(-12 : ℝ))
  sparse : SparseLaw A d W (powerBudget n (ξ / 4)) ((n : ℝ)^(-(ξ / 4)))
  fans : ∀ x y, x ≠ y → A.FanAt x y R (Fan.size n ξ) (insertionBudget n θ)
  route : n ≤ insertionBudget n θ
  length : mapBudget n θ ≤ mixerBudget n θ

variable {α β θ₀ : ℝ}

/-- B6.2.14. A single quantitative seed, including the ordered fan
through the very insertion horizon used in the contradiction. -/
theorem eventually_seed (hα : 0 < α) (hβ : 0 < β) (h₀ : 0 < θ₀)
    (ht : θ₀ ≤ 1 / 100000) :
    ∃ e ξ : ℝ, 0 < e ∧ e ≤ θ₀ ∧ 0 < ξ ∧ ξ ≤ θ₀ / 32 ∧
      ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) (A : DFA ι (Fin n)) (η P : ℝ) (w : List ι),
        η ≤ θ₀ → A.PhaseInput α β η P w →
        ∀ θ : ℝ, θ₀ ≤ θ → θ ≤ 1 / 100000 → A.LowGrowthAt θ →
        ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (W : Ω → List ι),
          Nonempty (Seed A (A.fullImage w) d W α θ₀ θ e ξ (P / (n : ℝ)^2) ((n : ℝ)^η)) := by
  obtain ⟨e, he, he', hchart⟩ := eventually_chart.{u, 0} hα h₀ ht
  obtain ⟨r, ξ, hr, hξ, hξ', hfan⟩ :=
    Fan.eventually_fans.{u} hα hβ (show 0 < θ₀ / 32 by positivity)
  refine ⟨e, ξ, he, he', hξ, hξ', ?_⟩
  filter_upwards [hchart, hfan, Fan.eventually_scale r h₀ hξ] with n ha hb hc
  intro ι A η P w hη h θ hθ hθ' hg
  obtain ⟨hi, hm, hp, hphys⟩ := ha ι A β η P w hη h θ hθ hθ' hg
  have hs := hc θ hθ hθ'
  have hf := (Nat.le_add_right _ _).trans hs.routes
  have hp' := hp.mono ((hf.trans hs.short).trans
    ((Nat.le_add_left _ n).trans hs.protection))
  obtain ⟨hd, hbranch⟩ := hb ι A (A.fullImage w) h.strong h.sync h.classes h.dense hp'
  obtain ⟨Ω, hΩ, d, W, hl, hw, hsp⟩ := hs.sparse_mixer hr h.strong hd hp hg hbranch hm
  obtain ⟨X, t, hrisk⟩ := hphys Ω d W hl hw
  exact ⟨Ω, hΩ, d, W, ⟨X, t, hrisk, hi, hp, hl, hw, hsp,
    fun x y hxy => Fan.longer (hbranch x y hxy) hf, hs.fan_length.trans hf, hs.mix⟩⟩

end Cerny.Chart
