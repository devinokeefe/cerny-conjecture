module

public import Cerny.FourRows

/-!
# Separation (27). Short tests over the coefficient field

For any row and any test subspace it suffices to examine words of
length less than n. The total of the row may vanish.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Module

variable {n : ℕ} {ι R : Type*} [Field R]
    (A : DFA ι (Fin n)) (b : Fin n → R)

def orbit (t : ℕ) : Submodule R (Fin n → R) :=
  Submodule.span R {c | ∃ v : List ι, v.length < t ∧ push R A v b = c}

theorem orbit_mem {t : ℕ} {v : List ι} (hv : v.length < t) :
    push R A v b ∈ orbit A b t :=
  Submodule.subset_span (s:={c | ∃ u : List ι, u.length < t ∧ push R A u b = c})
    ⟨v,hv,rfl⟩

theorem orbit_mono : Monotone (orbit A b) := by
  intro t t' ht
  apply Submodule.span_le.mpr
  rintro _ ⟨v,hv,rfl⟩
  exact orbit_mem A b (hv.trans_le ht)

theorem orbit_stops {t : ℕ} (h : orbit A b (t+1) ≤ orbit A b t)
    (v : List ι) : push R A v b ∈ orbit A b t := by
  have hs (i : ι) : orbit A b t ≤ (orbit A b t).comap (push R A [i]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change push R A [i] (push R A w b) ∈ orbit A b t
    rw [← push_append]
    exact h (orbit_mem A b (by simpa using hw))
  induction v using List.reverseRecOn with
  | nil => exact h (orbit_mem A b (by simp))
  | append_singleton v i ih =>
    rw [push_append]
    exact hs i ih

theorem orbit_full (v : List ι) : push R A v b ∈ orbit A b n := by
  have hg (t) (h : push R A v b ∉ orbit A b t) : t ≤ finrank R (orbit A b t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hle := orbit_mono A b (Nat.le_succ t)
      have ht : push R A v b ∉ orbit A b t := fun he => h (hle he)
      have hlt := lt_of_le_not_ge hle fun hr => ht (orbit_stops A b hr v)
      exact Nat.succ_le_of_lt ((ih ht).trans_lt (Submodule.finrank_lt_finrank_of_lt hlt))
  by_contra hn
  have h : orbit A b n ≠ ⊤ := fun he => hn (by rw [he]; exact Submodule.mem_top)
  have ht := Submodule.finrank_lt h
  rw [finrank_pi,Fintype.card_fin] at ht
  exact (not_lt_of_ge (hg _ hn)) ht

theorem orbit_test {W : Submodule R (Fin n → R)}
    (h : ∀ v : List ι, v.length < n → push R A v b ∈ W) (u : List ι) :
    push R A u b ∈ W := by
  have hl : orbit A b n ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    exact h v hv
  exact hl (orbit_full A b u)

end Cerny.Four
