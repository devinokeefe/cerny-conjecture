module

public import Cerny.RecordsFourRefresh

/-!
# Ratio four. Reading the stationary row

A point drawn from the physical mixer sees almost the normalized
stationary mass on any family of terminal labels. A cap violation
has a fixed cost in the number of far readings.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

theorem Refresh.floor (h : Refresh A X G w B ρ) (y : Fin n) (hy : y ∈ A.act X w) :
    999/1000 ≤ row A X G y := by
  apply (h.hit y hy).trans
  apply G.law.mean_mono
  intro i
  by_cases h₁ : y ∈ A.act X (G.word i)
  · rw [flag_of_true h₁]
    exact one_le_counts h₁
  · rw [flag_of_false h₁]
    exact counts_nonneg ..

theorem on_set (q : FiniteLaw (Fin n)) (T : Finset (Fin n)) :
    q.prob (fun y => y ∈ T) = ∑ y ∈ T, q.wt y := by
  have he (y : Fin n) : q.wt y * flag (y ∈ T) = if y ∈ T then q.wt y else 0 := by
    by_cases hy : y ∈ T <;> simp [hy,flag]
  simp only [FiniteLaw.prob, FiniteLaw.mean, he, ← sum_filter]
  simp

theorem traffic (hX : X.Nonempty) (h : Mixer A G.law G.word ρ)
    (hr : 0 < (R.card:ℝ)) (he : b⁻¹ * X.card = (R.card:ℝ))
    (u : List ι) (T : Finset (Fin n)) (x : Fin n) :
    (∑ y ∈ T, A.pushRow u (b⁻¹ • row A X G) y) ≤
      R.card * (ρ + G.law.prob (fun i => A.evalFrom x (G.word i ++ u) ∈ T)) := by
  let q := FiniteLaw.uniformOn X hX
  let W := fun i => G.word i ++ u
  let P := A.wordLaw G.law W q
  let P' := outputLaw A G.law W x
  have hl : P.lone P' ≤ ρ := by
    rw [FiniteLaw.lone_comm]
    exact (h.suffix u).input x q
  have hv : P'.prob (fun y => y ∈ T) =
      G.law.prob (fun i => A.evalFrom x (G.word i ++ u) ∈ T) :=
    G.law.mean_transport (fun i => A.evalFrom x (G.word i ++ u)) (fun y => flag (y ∈ T))
  have ht (y : Fin n) : A.pushRow u (b⁻¹ • row A X G) y = R.card * P.wt y := by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, row, push_meanCounts,
      meanCounts_eq A hX, ← mul_assoc, he]
  simp_rw [ht]
  rw [← mul_sum, ← on_set, ← hv]
  exact mul_le_mul_of_nonneg_left ((prob_compare P P' _).trans (add_le_add hl le_rfl)) hr.le

theorem lower_push (A : DFA ι (Fin n)) (u : List ι) (y : Fin n)
    (hp : ∀ x, 0 ≤ p x) (hx : ∀ x ∈ Y, 999/1000 ≤ p x) :
    ((Diffuse.cell A Y u y).card:ℝ) * (999/1000) ≤ A.pushRow u p y := by
  rw [← nsmul_eq_mul, ← sum_const, DFA.pushRow_apply]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (Diffuse.cell A Y u y)) (fun x _ _ => ?_))
  · apply sum_le_sum
    intro x hx'
    rw [ite_eq_left (mem_filter.mp hx').2]
    exact hx x (mem_filter.mp hx').1
  · split
    · exact hp _
    · exact le_rfl

theorem Refresh.far (h : Refresh A X G w B ρ) (hb : 0 < b)
    (hu : b ≤ 41/10) (u : List ι) (T : Finset (Fin n)) :
    flag (¬ Capped A (A.act X w) u T) ≤ Rowan.far A T (row A X G) b 4 u := by
  unfold Rowan.far
  by_cases hc : Capped A (A.act X w) u T
  · rw [flag_of_false (not_not.mpr hc)]
    exact Nat.cast_nonneg _
  rw [flag_of_true hc]
  apply Nat.one_le_cast.mpr
  apply card_pos.mpr
  unfold Capped at hc
  push Not at hc
  obtain ⟨y,hy,hy'⟩ := hc
  refine ⟨y,mem_filter.mpr ⟨hy,le_trans ?_ (le_abs_self _)⟩⟩
  rw [le_sub_iff_add_le, le_div_iff₀ hb]
  have hh := lower_push A u y (row_nonneg A X G) h.floor
  have h5 : (5:ℝ) ≤ (Diffuse.cell A (A.act X w) u y).card := by exact_mod_cast hy'
  norm_num
  linarith only [hu, hh, h5]

end Cerny.Four

