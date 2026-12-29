module

public import Cerny.FanPair
public import Cerny.RecordsLength
public import Mathlib.Data.Fintype.EquivFin

/-!
# Case B, §6.2. A fixed family of pair commands from the fan theorem

An embedding of the state set into R × Fin K supplies the encoding.
A common route appended to a fan preserves its second branches throughout
the suffix horizon by protection of R.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ α : Type*} [Fintype σ] {A : DFA α σ}
    {R : Finset σ} {s L J K N : ℕ}

/-- B6.2.8. The first output of every step has bounded ambiguity even
after a later command. -/
theorem protected_encoding (hR : Fintype.card σ ≤ R.card * K)
    (hp : A.Protected R N) :
    ∃ f : σ → σ, ∀ v : List α, v.length ≤ N → ∀ z, ∃ U : Finset σ,
      U.card ≤ K ∧ ∀ a, A.evalFrom (f a) v = z → a ∈ U := by
  classical
  have hcard : Fintype.card σ ≤ Fintype.card (↥R × Fin K) := by simpa using hR
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let f := fun a => (e a).1.val
  refine ⟨f, ?_⟩
  intro v hv z
  let U := Finset.univ.filter fun a => A.evalFrom (f a) v = z
  refine ⟨U, ?_, fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩⟩
  have he (a : ↥U) : A.evalFrom (f a.val) v = z := (Finset.mem_filter.mp a.property).2
  have hi : Function.Injective (fun a : ↥U => (e a.val).2) := by
    intro a b hab
    have h₁ : f a.val = f b.val :=
      hp v hv (e a.val).1.property (e b.val).1.property ((he a).trans (he b).symm)
    exact Subtype.ext (e.injective (Prod.ext (Subtype.ext h₁) hab))
  simpa using Fintype.card_le_of_injective _ hi

/-- B6.2.9. The fan command family with common roots recoded via R. -/
theorem exists_pair_routes {F : ℕ}
    (hc : A.StronglyConnected) (hR : Fintype.card σ ≤ R.card * K)
    (hfan : ∀ x y, x ≠ y → A.FanAt x y R s F)
    (hL : F + Fintype.card σ ≤ L)
    (hp : A.Protected R (Fintype.card σ + J * L)) :
    Nonempty (PairRoutes A s L J K) := by
  obtain ⟨f, hf⟩ := protected_encoding hR hp
  have hex (a b : σ) : ∃ w : Fin s → List α,
      (∀ i, (w i).length ≤ L) ∧
      (a ≠ b → ∀ i, A.evalFrom a (w i) = f a) ∧
      (a ≠ b → ∀ v : List α, v.length ≤ J * L →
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
  exact ⟨⟨W, hlen, f, h₁, fun v hv => hf v (by omega), h₂⟩⟩

end Cerny
