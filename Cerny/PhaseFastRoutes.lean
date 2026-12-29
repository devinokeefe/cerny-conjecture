module

public import Cerny.PhaseFastWidth

/-!
# Fast pair mixing, 3. A root code with specified image

These are the case B fan routes at zero suffix horizon, keeping track of
membership of the common root code in R.
-/

@[expose] public section
noncomputable section

namespace Cerny.FastPair

variable {σ α : Type*} [Fintype σ] {A : DFA α σ}
    {R : Finset σ} {s L K : ℕ}

/-- FP3.1. A root code with range in R. -/
theorem encoding (hR : Fintype.card σ ≤ R.card * K) :
    ∃ f : σ → σ, (∀ a, f a ∈ R) ∧ ∀ z, ∃ U : Finset σ,
      U.card ≤ K ∧ ∀ a, f a = z → a ∈ U := by
  classical
  have hcard : Fintype.card σ ≤ Fintype.card (↥R × Fin K) := by simpa using hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f := fun a => (e a).1.val
  refine ⟨f, fun a => (e a).1.property, ?_⟩
  intro z
  let U := Finset.univ.filter fun a => f a = z
  refine ⟨U, ?_, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have he (a : ↥U) : f a.val = z := (Finset.mem_filter.mp a.property).2
  have hi : Function.Injective (fun a : ↥U => (e a.val).2) := by
    intro a b hab
    have h₁ : f a.val = f b.val :=
      (he a).trans (he b).symm
    exact Subtype.ext (e.injective (Prod.ext (Subtype.ext h₁) hab))
  simpa using Fintype.card_le_of_injective _ hi

/-- FP3.2. The fan command family with common roots recoded via R. -/
theorem routes {F : ℕ}
    (hc : A.StronglyConnected) (hR : Fintype.card σ ≤ R.card * K)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R s F)
    (hL : F + Fintype.card σ ≤ L)
    (hp : A.Protected R (Fintype.card σ)) :
    ∃ P : PairRoutes A s L 0 K, ∀ a, P.code a ∈ R := by
  obtain ⟨f, hr, hf⟩ := encoding hR
  have hex (a b : σ) : ∃ w : Fin s → List α,
      (∀ i, (w i).length ≤ L) ∧
      (a ≠ b → ∀ i, A.evalFrom a (w i) = f a) ∧
      (a ≠ b → ∀ v : List α, v.length ≤ 0 * L →
        Function.Injective (fun i => A.evalFrom b (w i ++ v))) := by
    by_cases hab : a = b
    · exact ⟨fun _ => [], fun _ => Nat.zero_le _, fun h => (h hab).elim, fun h => (h hab).elim⟩
    obtain ⟨z, w, hlen, hw, hto, hi⟩ := hfan a b hab
    obtain ⟨u, hu, hc⟩ := hc.short_route z (f a)
    refine ⟨fun i => w i ++ u, ?_, ?_, ?_⟩
    · intro i
      rw [List.length_append]
      have := hlen i
      omega
    · intro _ i
      rw [DFA.evalFrom_of_append, hw i, hu]
    · intro _ v hv i j he
      apply hi
      apply hp (u ++ v) (by rw [List.length_append]; omega) (hto i) (hto j)
      simpa only [DFA.evalFrom_of_append] using he
  choose W hlen h₁ h₂ using hex
  refine ⟨⟨W, hlen, f, h₁, ?_, h₂⟩, hr⟩
  intro v hv z
  have he : v = [] := by simpa using hv
  subst v
  simpa using hf z

end Cerny.FastPair
