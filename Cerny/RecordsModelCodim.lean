module

public import Cerny.RecordsModelInput

/-!
# Common linear model (55). Cost of all frequently valid equations

Intersecting with one proper kernel lowers dimension by one. It lowers
the mean dimension of the sum with U by at least the frequency with
which the equation already vanishes on U.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Module

variable {Ω I : Type*} [Fintype Ω] {n : ℕ}

private theorem cut_one (V : Submodule ℚ (Fin n → ℚ))
    (f : (Fin n → ℚ) →ₗ[ℚ] ℚ) :
    finrank ℚ V ≤ finrank ℚ (V ⊓ LinearMap.ker f : Submodule ℚ (Fin n → ℚ)) + 1 := by
  have he := Submodule.finrank_sup_add_finrank_inf_eq V (LinearMap.ker f)
  have hr := f.finrank_range_add_finrank_ker
  have hf := Submodule.finrank_le (LinearMap.range f)
  rw [finrank_self] at hf
  have hv := Submodule.finrank_le (V ⊔ LinearMap.ker f : Submodule ℚ (Fin n → ℚ))
  omega

private def joined (d : FiniteLaw Ω) (U : Ω → Submodule ℚ (Fin n → ℚ))
    (V : Submodule ℚ (Fin n → ℚ)) : ℝ :=
  d.mean fun j => (finrank ℚ ↥(V ⊔ U j) : ℝ)

private theorem joined_cut (d : FiniteLaw Ω) (U : Ω → Submodule ℚ (Fin n → ℚ))
    (V : Submodule ℚ (Fin n → ℚ)) (f : (Fin n → ℚ) →ₗ[ℚ] ℚ)
    {b : Fin n → ℚ} (hb : b ∈ V) (hf : f b ≠ 0) :
    joined d U (V ⊓ LinearMap.ker f) + d.prob (fun j => ∀ x ∈ U j, f x = 0) ≤
      joined d U V := by
  let V' := V ⊓ LinearMap.ker f
  unfold joined FiniteLaw.prob
  rw [← FiniteLaw.mean_add]
  apply d.mean_mono
  intro j
  have hle : V' ⊔ U j ≤ V ⊔ U j := sup_le_sup inf_le_left le_rfl
  by_cases h : ∀ x ∈ U j, f x = 0
  · have hk : V' ⊔ U j ≤ LinearMap.ker f :=
      sup_le inf_le_right (fun x hx => LinearMap.mem_ker.mpr (h x hx))
    have hlt : V' ⊔ U j < V ⊔ U j := lt_of_le_not_ge hle fun hge =>
      hf (LinearMap.mem_ker.mp (hk (hge (Submodule.mem_sup_left hb))))
    rw [flag_of_true h]
    exact_mod_cast Nat.succ_le_of_lt (Submodule.finrank_lt_finrank_of_lt hlt)
  rw [flag_of_false h, add_zero]
  exact_mod_cast Submodule.finrank_mono hle

theorem common_codim (W : Submodule ℚ (Fin n → ℚ)) (d : FiniteLaw Ω)
    (U : Ω → Submodule ℚ (Fin n → ℚ)) (f : I → ((Fin n → ℚ) →ₗ[ℚ] ℚ))
    (he : ∀ j, U j ≤ W) {E π : ℝ}
    (hc : ∀ j, (finrank ℚ W : ℝ) ≤ finrank ℚ (U j) + E)
    (hp : 0 < π) (hs : ∀ i, π ≤ d.prob (fun j => ∀ b ∈ U j, f i b = 0)) :
    ∃ V ≤ W, (finrank ℚ W : ℝ) ≤ finrank ℚ V + E / π ∧ ∀ i, ∀ b ∈ V, f i b = 0 := by
  classical
  suffices hall : ∀ k : ℕ, ∀ V ≤ W, finrank ℚ V = k →
      π * ((finrank ℚ W : ℝ) - finrank ℚ V) + joined d U V ≤ finrank ℚ W →
      ∃ V ≤ W, (finrank ℚ W : ℝ) ≤ finrank ℚ V + E / π ∧ ∀ i, ∀ b ∈ V, f i b = 0 by
    apply hall _ W le_rfl rfl
    rw [sub_self, mul_zero, zero_add]
    exact d.mean_le fun j => Nat.cast_le.mpr (Submodule.finrank_mono (sup_le le_rfl (he j)))
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro V hv hk hprice
    by_cases h : ∀ i, ∀ b ∈ V, f i b = 0
    · refine ⟨V,hv,?_,h⟩
      have hl : (finrank ℚ W : ℝ) - E ≤ joined d U V := by
        apply d.le_mean
        intro j
        have hju : U j ≤ V ⊔ U j := le_sup_right
        exact (sub_le_iff_le_add.mpr (hc j)).trans (Nat.cast_le.mpr (Submodule.finrank_mono hju))
      rw [add_comm, ← sub_le_iff_le_add, le_div_iff₀ hp]
      linarith only [hl,hprice]
    push Not at h
    obtain ⟨i,b,hb,hf⟩ := h
    let V' := V ⊓ LinearMap.ker (f i)
    have hlt : V' < V := lt_of_le_not_ge inf_le_left fun hge =>
      hf (LinearMap.mem_ker.mp (hge hb).2)
    have hlt' := Submodule.finrank_lt_finrank_of_lt hlt
    rw [hk] at hlt'
    apply ih _ hlt' V' (hlt.le.trans hv) rfl
    have h₁ : (finrank ℚ V : ℝ) ≤ finrank ℚ V' + 1 := by
      exact_mod_cast cut_one V (f i)
    have h₂ : joined d U V' + π ≤ joined d U V :=
      (add_le_add le_rfl (hs i)).trans (joined_cut d U V (f i) hb hf)
    linarith only [hprice,h₂,mul_le_mul_of_nonneg_left h₁ hp.le]

end Cerny.Model

