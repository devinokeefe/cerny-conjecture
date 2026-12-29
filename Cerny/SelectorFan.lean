module

public import Cerny.SelectorSlice
public import Cerny.SelectorFinite
public import Cerny.Fan

/-!
# Case B, Part 3.2. A fan from a separated ordered pair

At each step the number of branches grows by one at cost at most
2n+|b|. The final first output is separated from every second output
through the residual horizon, and the entire set is protected there.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {x y p : σ} {b : List α} {B J i L : ℕ}

/-- The version retaining the actual set of second outputs and witnesses. -/
theorem Separated.fan_slice (h : A.Separated x y J)
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hp : A.Private (A.fullImage b) p B)
    (hb : J ≤ B) (hi : i * (2 * Fintype.card σ + b.length) ≤ J) :
    ∃ t S, A.FanSlice x y (i * (2 * Fintype.card σ + b.length)) J t S ∧ S.card = i + 1 := by
  induction i with
  | zero =>
    rw [zero_mul]
    refine ⟨x, {y}, ⟨Finset.singleton_nonempty _, ?_, ?_⟩, by simp⟩
    · intro w _ a ha d hd _
      exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hd).symm
    intro z hz
    exact ⟨[], le_rfl, rfl, (Finset.mem_singleton.mp hz).symm⟩
  | succ i ih =>
    rw [Nat.succ_mul] at hi ⊢
    obtain ⟨t, S, hsl, hcard⟩ := ih (by omega)
    obtain ⟨t', S', hsl', hcard'⟩ := hsl.extend h hc hs hp hb le_rfl hi
    exact ⟨_, _, hsl', by rw [hcard', hcard]⟩

omit [Fintype σ] [DecidableEq σ] in
theorem FanSlice.fanWords {t : σ} {S : Finset σ} (h : A.FanSlice x y L J t S)
    {i : ℕ} (hi : S.card = i) :
    ∃ u : Fin i → List α, (∀ j, (u j).length ≤ L) ∧
      (∀ j, A.evalFrom x (u j) = t) ∧ (∀ j, A.evalFrom y (u j) ∈ S) ∧
      Function.Injective (fun j => A.evalFrom y (u j)) := by
  classical
  let g : Fin i ≃ ↥S := (Fintype.equivFinOfCardEq (by simpa using hi)).symm
  choose u hu h₁ h₂ using fun j : Fin i => h.reach (g j) (g j).property
  refine ⟨u, hu, h₁, fun j => by rw [h₂ j]; exact (g j).property, ?_⟩
  intro j k he
  apply g.injective
  apply Subtype.ext
  exact (h₂ j).symm.trans (he.trans (h₂ k))

omit [Fintype σ] [DecidableEq σ] in
theorem FanSlice.fanAt {t : σ} {S : Finset σ} (h : A.FanSlice x y L J t S)
    {i : ℕ} (hi : S.card = i) : A.FanAt x y S i L := ⟨t, h.fanWords hi⟩

theorem Separated.protected_fan (h : A.Separated x y J)
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hp : A.Private (A.fullImage b) p B)
    (hb : J ≤ B) (hi : i * (2 * Fintype.card σ + b.length) ≤ L) (hl : L ≤ J) :
    ∃ t : σ, ∃ u : Fin (i + 1) → List α, (∀ j, (u j).length ≤ L) ∧
      (∀ j, A.evalFrom x (u j) = t) ∧
      Function.Injective (fun j => A.evalFrom y (u j)) ∧
      (∀ j, A.evalFrom y (u j) ≠ t) ∧
      A.Protected (insert t (Finset.univ.image (fun j => A.evalFrom y (u j)))) (J - L) := by
  obtain ⟨t, S, hsl, hcard⟩ := h.fan_slice hc hs hp hb (hi.trans hl)
  obtain ⟨u, hu, ht, hm, hinj⟩ := hsl.fanWords hcard
  refine ⟨t, u, fun j => (hu j).trans hi, ht, hinj, ?_, ?_⟩
  · intro j he
    exact h (u j) ((hu j).trans (hi.trans hl)) ((ht j).trans he.symm)
  apply ((hsl.protect_all h (hi.trans hl)).mono (Nat.sub_le_sub_left hi J)).restrict
  apply Finset.insert_subset_insert
  intro z hz
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hz
  exact hm j

end DFA
