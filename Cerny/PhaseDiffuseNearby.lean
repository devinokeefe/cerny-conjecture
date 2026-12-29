module

public import Cerny.PhaseDiffuseCollision

/-!
# G12. Ordered growth forces many nearby pairs with distinct first and second labels

The proof uses two ordered maps with the same transcript. Their
permutation completions give the nearby pairs without a matching
selection algorithm.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n D H N B L : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {u v w : List ι} {M : Fin n → Fin n → ℝ} {r t E : ℝ}

def Nearby (Y : Finset (Fin n)) (M : Fin n → Fin n → ℝ) (t : ℝ) (B : ℕ) : Prop :=
  ∃ X ⊆ Y, B ≤ X.card ∧ ∃ σ : Equiv.Perm (Fin n), ∀ x ∈ X,
    σ x ∈ Y ∧ x ≠ σ x ∧ rowDist M x (σ x) < t

/-- The two endpoints of a pair are images of the same domain label. -/
theorem nearby_of_collision {π σ : Equiv.Perm (Fin n)}
    (hp : Completion A Y v π D) (hq : Completion A Y w σ D) (hd : D ≤ B)
    {P Q : Finset (Fin n)} (hP : P.card ≤ B) (hQ : Q.card ≤ B)
    (hclose : ∀ x, x ∉ P → x ∉ Q → rowDist M (π x) (σ x) < t)
    (hfar : 5*B < (univ.filter fun x : ↥Y => A.evalFrom x.val v ≠ A.evalFrom x.val w).card) :
    Nearby Y M t B := by
  let W := univ.filter fun x : ↥Y => A.evalFrom x.val v ≠ A.evalFrom x.val w
  let C := W.image Subtype.val
  let P' := Y.filter fun x => A.evalFrom x v ≠ π x
  let Q' := Y.filter fun x => A.evalFrom x w ≠ σ x
  let R := (P ∪ Q) ∪ (P' ∪ Q')
  have hR : R.card ≤ 4 * B := by
    have h := (card_union_le (P ∪ Q) (P' ∪ Q')).trans
      (Nat.add_le_add ((card_union_le P Q).trans (Nat.add_le_add hP hQ))
        ((card_union_le P' Q').trans (Nat.add_le_add hp.error hq.error)))
    unfold R
    omega
  have hh (x : Fin n) (hx : x ∈ C \ R) :
      x ∈ Y ∧ π x ≠ σ x ∧ rowDist M (π x) (σ x) < t := by
    obtain ⟨hx, hn⟩ := mem_sdiff.mp hx
    obtain ⟨x, hm, rfl⟩ := mem_image.mp hx
    have hv : A.evalFrom x.val v = π x.val := by
      by_contra he
      exact hn (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨x.property, he⟩)))
    have hw : A.evalFrom x.val w = σ x.val := by
      by_contra he
      exact hn (mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨x.property, he⟩)))
    have hne := (mem_filter.mp hm).2
    rw [hv, hw] at hne
    exact ⟨x.property, hne, hclose _ (fun h => hn (mem_union_left _ (mem_union_left _ h)))
      (fun h => hn (mem_union_left _ (mem_union_right _ h)))⟩
  refine ⟨(C \ R).image π, ?_, ?_, π.symm.trans σ, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact (hp.keeps x).mpr (hh x hx).1
  · rw [card_image_of_injective _ π.injective]
    have hC : 5 * B < C.card := by
      unfold C
      rw [card_image_of_injective _ Subtype.val_injective]
      exact hfar
    have := card_le_card (show C ⊆ (C \ R) ∪ R from by
      intro x hx; simp [hx])
    have := card_union_le (C \ R) R
    omega
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  exact ⟨(hq.keeps x).mpr (hh x hx).1, (hh x hx).2⟩

/-- G12.1. The ordered count is an actual count of maps on Y. -/
theorem nearby
    (hn : 2 ≤ n) (code : Coding M r t E N B)
    (inv : Invariant A (A.fullImage u) D H M E) (hd : D ≤ B)
    (hu : L + u.length ≤ H)
    (hl : ∀ v : List ι, v.length ≤ H → (A.fullImage u).card -
      (A.act (A.fullImage u) v).card ≤ D)
    (hlarge : (5*N + 3*(5*B) : ℕ) * Real.log n < Real.log ((A.orderedReturns u L).card)) :
    Nearby (A.fullImage u) M t B := by
  classical
  let U := A.fullImage u
  let I := A.orderedReturns u L
  have hi : I.Nonempty := ⟨_, (A.mem_orderedReturns u).mpr ⟨[], Nat.zero_le _, rfl⟩⟩
  have : Nonempty ↥I := by obtain ⟨i, hi⟩ := hi; exact ⟨⟨i, hi⟩⟩
  have hw (f : ↥I) : ∃ w : List ι, w.length ≤ H ∧
      (fun x : ↥U => A.evalFrom x.val w) = f.val ∧ A.act U w ⊆ U := by
    obtain ⟨v, hv, he⟩ := (A.mem_orderedReturns u).mp f.property
    refine ⟨v ++ u, ?_, he, (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset v u)⟩
    rw [List.length_append]
    exact (Nat.add_le_add hv le_rfl).trans hu
  choose w hlen hword hret using hw
  choose π hπ using fun f => complete (hret f) (hl _ (hlen f))
  choose z hz T ht hm using fun f => code.transcript (inv _ (hlen f) _ (hπ f))
  have hcard := transcript_too_small (M := M) (r := r) (Y := U) hn
    (Fintype.card_pos (α := ↥I)) (B := 5*B) (N := N) (by
      rw [Fintype.card_coe]; exact hlarge)
  obtain ⟨i,j,he,hfar⟩ := far_collision z (fun f => f.val) Subtype.val_injective hcard
  refine nearby_of_collision (hπ i) (hπ j) hd (ht i) (ht j) ?_ ?_
  · intro x h₁ h₂
    by_contra! hh
    obtain ⟨l, hl⟩ := hz i _ _ hh
    apply hl
    rw [hm i _ h₁, he, hm j _ h₂]
  rw [← hword i, ← hword j] at hfar
  exact hfar

end Cerny.Diffuse
