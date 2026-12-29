module

public import Cerny.PhaseDiffuseTranscript
public import Cerny.CaseAOrdered

/-!
# G11. Two ordered returns sharing a transcript and differing on many labels
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {I X Ω σ : Type*} [Fintype I] [Nonempty I] [Fintype X] [Fintype Ω] [Fintype σ]
    [DecidableEq σ] {B : ℕ}

omit [Fintype σ] in
theorem correction (f g : Ω → σ)
    (h : (univ.filter fun x => f x ≠ g x).card ≤ B) :
    ∃ L : Fin B → Option (Ω × σ),
      (∀ x, f x ≠ g x → ∃ j, L j = some (x, f x)) ∧
      ∀ x y j, L j = some (x,y) → f x = y := by
  classical
  let D := univ.filter fun x => f x ≠ g x
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥D ≤ Fintype.card (Fin B) by simpa using h)
  let a := fun x : ↥D => some (x.val, f x.val)
  let L := Function.extend e a (fun _ => none)
  refine ⟨L, ?_, ?_⟩
  · intro x hx
    let b : ↥D := ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
    exact ⟨e b, e.injective.extend_apply a _ b⟩
  intro x y j he
  by_cases hj : ∃ b, e b = j
  · obtain ⟨b, rfl⟩ := hj
    unfold L at he
    rw [e.injective.extend_apply] at he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
    rfl
  simp [L, hj] at he

theorem far_collision (z : I → X) (f : I → Ω → σ) (hi : Function.Injective f)
    (hcard : Fintype.card (X × (Fin B → Option (Ω × σ))) < Fintype.card I) :
    ∃ i j, z i = z j ∧ B < (univ.filter fun x => f i x ≠ f j x).card := by
  classical
  by_contra! hn
  let u := Function.invFun z
  have hz (i : I) : z (u (z i)) = z i := Function.invFun_eq ⟨i, rfl⟩
  choose L hL he using fun i => correction _ _ (hn i (u (z i)) (hz i).symm)
  have hfix (i j : I) (h : L i = L j) (x : Ω) (hx : f i x ≠ f (u (z i)) x) :
      f j x = f i x := by
    obtain ⟨l, hl⟩ := hL _ _ hx
    rw [h] at hl
    exact he _ _ _ _ hl
  apply (not_le_of_gt hcard)
  apply Fintype.card_le_of_injective (fun i => (z i, L i))
  intro i j hij
  obtain ⟨hz, hℓ⟩ := Prod.mk.inj hij
  apply hi
  ext x
  by_cases h₁ : f i x ≠ f (u (z i)) x
  · exact (hfix i j hℓ x h₁).symm
  by_cases h₂ : f j x ≠ f (u (z j)) x
  · exact hfix j i hℓ.symm x h₂
  rw [not_ne_iff.mp h₁, not_ne_iff.mp h₂, hz]

variable {n N : ℕ} {M : Fin n → Fin n → ℝ} {Y : Finset (Fin n)} {r : ℝ}

theorem transcript_card (hn : 2 ≤ n) :
    Fintype.card ((Fin N → Probe n (levels M r)) ×
      (Fin B → Option (↥Y × Fin n))) ≤ n^(5*N + 3*B) := by
  have hc : Y.card ≤ n := by simpa using card_le_univ Y
  have h₁ : n^2 + 1 ≤ n^3 := by
    have hp : 1 ≤ n^2 := one_le_pow₀ (by omega)
    rw [pow_succ]
    nlinarith
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fun, Probe,
    Fintype.card_fin, Fintype.card_coe]
  rw [pow_add, pow_mul, pow_mul]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) (Nat.pow_le_pow_left ?_ _)
  · apply (Nat.mul_le_mul_left _ ((levels_size M r).trans h₁)).trans
    rw [← sq, ← pow_add]
  apply le_trans _ h₁
  rw [sq]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hc) le_rfl

omit [Nonempty I] in
theorem transcript_too_small (hn : 2 ≤ n) (hI : 0 < Fintype.card I)
    (hg : (5*N + 3*B : ℕ) * Real.log n < Real.log (Fintype.card I)) :
    Fintype.card ((Fin N → Probe n (levels M r)) ×
      (Fin B → Option (↥Y × Fin n))) < Fintype.card I := by
  apply lt_of_le_of_lt (transcript_card hn)
  apply (Nat.cast_lt (α := ℝ)).mp
  have hn₀ : 0 < n := by omega
  rw [Nat.cast_pow]
  apply (Real.log_lt_log_iff (by positivity) (Nat.cast_pos.mpr hI)).mp
  rwa [Real.log_pow]

end Cerny.Diffuse
