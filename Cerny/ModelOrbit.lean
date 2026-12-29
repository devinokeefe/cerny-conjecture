module

public import Cerny.ModelFeature
public import Cerny.FourOrbit

/-!
# Common linear model (60). Short spanning tests for the assigned coefficients

Synchronization and strong connectivity send the tuple to any constant.
The linear orbit test extends the resulting span from short words.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset
open scoped Classical

variable {n : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {I Z : Finset (Fin n)}
    {α : Fin n → Coef I}

/-- An assignment preserves every sampled column. -/
def Assigned (α : Fin n → Coef I) : Prop :=
  ∀ x : I, α x.val = Pi.single x 1

def mix (α : Fin n → Coef I) : (Fin n → ℚ) →ₗ[ℚ] Coef I :=
  ∑ x, (LinearMap.proj x).smulRight (α x)

def column (A : DFA ι (Fin n)) (Z : Finset (Fin n)) (α : Fin n → Coef I)
    (h : List ι) : Coef I :=
  ∑ x ∈ Z, α (A.evalFrom x h)

theorem mix_push (A : DFA ι (Fin n)) (Z : Finset (Fin n)) (α : Fin n → Coef I)
    (h : List ι) :
    mix α (push ℚ A h (fun x => if x ∈ Z then 1 else 0)) = column A Z α h := by
  simp only [mix,column,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply,
    push_apply,Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [ite_smul]

theorem column_total (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hz : 0 < Z.card) (hα : Assigned α) (N : Submodule ℚ (Coef I))
    (hN : ∀ w : List ι, w.length < n → column A Z α w ∈ N) :
    ∀ c : Coef I, c ∈ N := by
  let b : Fin n → ℚ := fun x => if x ∈ Z then 1 else 0
  have hh : ∀ w : List ι, w.length < n → push ℚ A w b ∈ N.comap (mix α) := by
    intro w hw
    dsimp only [b]
    rw [Submodule.mem_comap,mix_push]
    exact hN w hw
  obtain ⟨u,hu⟩ := hs
  have hj (x : I) : Pi.single x 1 ∈ N := by
    obtain ⟨v,hv⟩ := hc (A.evalFrom x.val u) x.val
    have he (y : Fin n) : A.evalFrom y (u ++ v) = x.val := by
      rw [DFA.evalFrom_of_append,hu y x.val,hv]
    have h := orbit_test A b hh (u++v)
    rw [Submodule.mem_comap] at h
    dsimp only [b] at h
    rw [mix_push,column] at h
    simp only [he,hα x,sum_const,← Nat.cast_smul_eq_nsmul ℚ] at h
    have hp : (Z.card:ℚ) ≠ 0 := by positivity
    simpa only [inv_smul_smul₀ hp] using N.smul_mem (Z.card:ℚ)⁻¹ h
  intro c
  have he : (∑ x : I, c x • (Pi.single x 1 : Coef I)) = c := by
    funext y
    rw [Finset.sum_apply,sum_eq_single y]
    · simp
    · intro x _ h
      simp [Ne.symm h]
    · simp
  rw [← he]
  exact N.sum_mem fun x _ => N.smul_mem _ (hj x)

theorem column_menu (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hz : 0 < Z.card) (hα : Assigned α) :
    ∃ H : Finset (List ι), H.card ≤ I.card ∧ (∀ h ∈ H, List.length h ≤ n) ∧
      ∀ N : Submodule ℚ (Coef I), (∀ h ∈ H, column A Z α h ∈ N) → ∀ c, c ∈ N := by
  let P := {c | ∃ h : List ι, h.length < n ∧ column A Z α h = c}
  obtain ⟨s, hsub, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℚ P
  have hx : s.card ≤ I.card := by
    rw [hcard]
    exact (Submodule.finrank_le _).trans_eq (by simp [Coef])
  have he (x : ↥s) : ∃ h : List ι, h.length < n ∧ column A Z α h = x.val :=
    hsub x.property
  choose w hw hz' using he
  let H := univ.image w
  refine ⟨H, card_image_le.trans (by simpa using hx), ?_, ?_⟩
  · intro g hg
    obtain ⟨x, _, rfl⟩ := mem_image.mp hg
    exact (hw x).le
  intro N hN
  have hl : Submodule.span ℚ P ≤ N := by
    rw [← hspan]
    apply Submodule.span_le.mpr
    intro x hx
    have hu := hN (w ⟨x, hx⟩) (mem_image_of_mem _ (mem_univ _))
    rw [hz'] at hu
    exact hu
  exact column_total hc hs hz hα N fun v hv =>
    hl (Submodule.subset_span (s:=P) ⟨v,hv,rfl⟩)

end Cerny.Model
