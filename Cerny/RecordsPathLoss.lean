module

public import Cerny.RecordsCalibration
public import Cerny.PhaseReturnHits

/-!
# S2. Rank control along the selected path

The full image of a complete path is contained in the image of the
chart after each proper suffix. The preceding mixer costs at most
one additional unit of the early loss.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Chart

universe u

variable {n : ℕ} {ι : Type u} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {B : List ι} {p : FiniteLaw Ω} {W : Ω → List ι}
    {H b d d₀ : ℕ} {α δ : ℝ}

omit [Fintype Ω] in
theorem full_path (A : DFA ι (Fin n)) (B : List ι) (W : Ω → List ι)
    (is : List Ω) (hp : 0 < is.length) :
    A.fullImage (pathWord (fun i => W i ++ B) is) ⊆ A.fullImage B := by
  induction is with
  | nil => simp at hp
  | cons i is ih =>
    rw [pathWord]
    by_cases h : is = []
    · simp only [h, pathWord, List.append_nil]
      exact A.fullImage_append_subset _ _
    exact (A.fullImage_append_subset _ _).trans (ih (List.length_pos_of_ne_nil h))

omit [Fintype Ω] in
theorem suffix_subset (A : DFA ι (Fin n)) (B : List ι) (W : Ω → List ι)
    (is : List Ω) (s : List ι)
    (hs : s ∈ pathTerms [] (fun i => W i ++ B) is) :
    let G := fun i => W i ++ B
    (∃ js : List Ω, js.length ≤ is.length ∧ s = pathWord G js) ∧
    A.fullImage (pathWord G is) ⊆ A.act (A.fullImage B) s := by
  induction is with
  | nil => simp [pathTerms] at hs
  | cons i is ih =>
    rw [pathTerms, List.mem_cons] at hs
    rcases hs with hs|hs
    · subst s
      simp only [List.nil_append, pathWord]
      refine ⟨⟨is, by simp, rfl⟩, ?_⟩
      rw [DFA.fullImage_append]
      exact A.act_mono (A.fullImage_append_subset _ _) _
    obtain ⟨⟨js, hj, he⟩, hsub⟩ := ih hs
    refine ⟨⟨js, hj.trans (by simp), he⟩, ?_⟩
    rw [pathWord]
    exact (A.fullImage_append_subset _ _).trans hsub

namespace FullInput

variable (f : FullInput A B H b d d₀ α δ p W)
include f

theorem path_loss (is : List Ω) :
    let G := fun i => W i ++ B
    A.act (A.fullImage B) (pathWord G is) ⊆ A.fullImage B ∧
      A.rank B - (A.act (A.fullImage B) (pathWord G is)).card ≤ is.length * d₀ := by
  intro G
  induction is with
  | nil => simp [pathWord, DFA.rank]
  | cons i is ih =>
    have hsub : A.act (A.fullImage B) (G i) ⊆ A.fullImage B :=
      (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset _ _)
    have he : A.rank B - (A.act (A.fullImage B) (G i)).card ≤ d₀ := by
      simpa only [DFA.rank, DFA.fullImage_append] using f.early i
    have hcost := A.loss_subset hsub (pathWord G is)
    rw [pathWord, DFA.act_append, List.length_cons, Nat.succ_mul]
    refine ⟨(A.act_mono hsub _).trans ih.1, ?_⟩
    rw [DFA.rank] at he ⊢
    have htail := ih.2
    rw [DFA.rank] at htail
    omega

theorem suffix_missing (is : List Ω) (hp : 0 < is.length)
    (s : List ι) (hs : s ∈ pathTerms [] (fun i => W i ++ B) is) (i : Ω) :
    (A.fullImage (pathWord (fun j => W j ++ B) is) \
      A.act (A.fullImage B) ((W i ++ B) ++ s)).card ≤ (is.length + 1) * d₀ := by
  obtain ⟨⟨js, hlen, rfl⟩, _⟩ := suffix_subset A B W is s hs
  have h := f.path_loss (i :: js)
  simp only [List.length_cons, pathWord] at h
  have hs := full_path A B W is hp
  apply le_trans (Finset.card_le_card (Finset.sdiff_subset_sdiff hs (Finset.Subset.refl _)))
  rw [Finset.card_sdiff_of_subset h.1]
  exact h.2.trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ hlen))

end FullInput

end Cerny.Scale
