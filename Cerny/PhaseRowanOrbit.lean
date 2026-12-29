module

public import Cerny.PhaseRowanReadout

/-!
# Rowan. A short basis for the orbit of an arbitrary row

Rows used in separation may have total mass zero. One needs their full
orbit, without a conclusion that it is the ambient space.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Module

variable {n : ℕ} {ι : Type*} (A : DFA ι (Fin n)) (r : Fin n → ℝ)

theorem orbit_of_step {t : ℕ}
    (heq : A.shortSpan r (t+1) ≤ A.shortSpan r t) :
    ∀ u, A.pushRow u r ∈ A.shortSpan r t := by
  have hstable (a : ι) :
      A.shortSpan r t ≤ (A.shortSpan r t).comap (A.pushRow [a]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change A.pushRow [a] (A.pushRow w r) ∈ A.shortSpan r t
    rw [← A.pushRow_append]
    exact heq (A.mem_shortSpan r _ (by simpa using hw))
  intro u
  induction u using List.reverseRecOn with
  | nil => exact heq (A.mem_shortSpan r _ (by simp))
  | append_singleton w a ih =>
    rw [A.pushRow_append]
    exact hstable a ih

theorem orbit_short (u : List ι) : A.pushRow u r ∈ A.shortSpan r n := by
  have hg (t : ℕ) (h : A.pushRow u r ∉ A.shortSpan r t) :
      t ≤ finrank ℝ (A.shortSpan r t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hmono := A.shortSpan_mono r (Nat.le_succ t)
      have hn : A.pushRow u r ∉ A.shortSpan r t := fun he => h (hmono he)
      have hlt : A.shortSpan r t < A.shortSpan r (t+1) :=
        lt_of_le_not_ge hmono fun hrev => hn (orbit_of_step A r hrev u)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn)
        (Submodule.finrank_lt_finrank_of_lt hlt))
  by_contra hn
  have ht : A.shortSpan r n ≠ ⊤ := by
    intro he
    exact hn (he.symm ▸ Submodule.mem_top)
  have h := Submodule.finrank_lt ht
  rw [finrank_pi, Fintype.card_fin] at h
  exact (not_lt_of_ge (hg _ hn)) h

/-- R2.1. Choose at most n short words before selecting any terminal
column. Every linear identity on this basis extends to the whole orbit. -/
theorem orbit_menu :
    ∃ S : Finset (List ι), S.card ≤ n ∧ (∀ g ∈ S, List.length g ≤ n) ∧
      ∀ M : Submodule ℝ (Fin n → ℝ), (∀ g ∈ S, A.pushRow g r ∈ M) →
        ∀ u : List ι, A.pushRow u r ∈ M := by
  classical
  obtain ⟨s, hsub, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn
    ℝ (A.shortRows r n)
  have hx : s.card ≤ n := by
    rw [hcard]
    exact (Submodule.finrank_le _).trans_eq (by simp)
  have he (x : ↥s) : ∃ g : List ι, g.length < n ∧ A.pushRow g r = x.val :=
    hsub x.property
  choose w hw hz using he
  let S := Finset.univ.image w
  refine ⟨S, Finset.card_image_le.trans (by simpa using hx), ?_, ?_⟩
  · intro g hg
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hg
    exact (hw x).le
  intro M hM u
  have hl : A.shortSpan r n ≤ M := by
    unfold DFA.shortSpan
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro x hx
    have hu := hM (w ⟨x, hx⟩) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    rw [hz] at hu
    exact hu
  exact hl (orbit_short A r u)

/-- A prescribed target can be transported as a multiple of the conserved
total. This permits a basis of n words also in the constant-target case. -/
theorem orbit_readings :
    ∃ S : Finset (List ι), S.card ≤ n ∧ (∀ g ∈ S, List.length g ≤ n) ∧
      ∀ t : List ι, ∀ y : Fin n, ∀ c : ℝ,
        (∀ g ∈ S, A.pushRow (g ++ t) r y = c * (∑ x, r x)) →
        ∀ v, A.pushRow (v ++ t) r y = c * (∑ x, r x) := by
  obtain ⟨S, hs, hl, he⟩ := orbit_menu A r
  refine ⟨S, hs, hl, ?_⟩
  intro t y c hh v
  let M : Submodule ℝ (Fin n → ℝ) := {
    carrier := {f | A.pushRow t f y = c * (∑ x, f x)}
    zero_mem' := by simp
    add_mem' := by
      intro f g hf hg
      change A.pushRow t f y = _ at hf
      change A.pushRow t g y = _ at hg
      simp only [Set.mem_ofPred_eq, map_add, Pi.add_apply, Finset.sum_add_distrib, hf, hg, mul_add]
    smul_mem' := by
      intro a f hf
      change A.pushRow t f y = _ at hf
      simp only [Set.mem_ofPred_eq, map_smul, Pi.smul_apply, smul_eq_mul, hf, ← Finset.mul_sum]
      ring }
  have hm (g : List ι) (hg : g ∈ S) : A.pushRow g r ∈ M := by
    change A.pushRow t (A.pushRow g r) y = c * (∑ x, A.pushRow g r x)
    rw [A.pushRow_sum, ← A.pushRow_append]
    exact hh g hg
  have hu := he M hm v
  change A.pushRow t (A.pushRow v r) y = c * (∑ x, A.pushRow v r x) at hu
  rw [A.pushRow_sum, ← A.pushRow_append] at hu
  exact hu

end Cerny.Rowan
