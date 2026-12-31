module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.MarkAt

/-!
# The amplification of short lists at one size (modified copy of RecordsMarkIterate)

`Cerny.Pulse.Base.step`, `steps` and `amplify` choose the step exponents by `exists_between` and
the number of steps by `exists_nat_gt`. Here the choices are explicit:

* the number of steps is `N = ⌊18 (g - β₀)/(p - 2)⌋₊ + 1`, so each step raises the class
  exponent by less than half of the allowed `(p - 2)/9`;
* the class exponent, the list exponent and the time move linearly in `N` equal steps;
* every step uses the same `a` and `r`, and the step margins `τ_i` are all at least `τlow`.

So the margin of the result is `min μ₀ τlow`, an explicit `min` formula in the inputs, and one
size condition `n^λ ≥ M` covers every step.
-/

@[expose] public section

namespace Cerny.Effective.Pulse

open Cerny Cerny.Pulse Cerny.Marker Real

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

theorem BaseAt.mono {B : List ι} {β z t σ σ' : ℝ} (h : BaseAt A B β z t σ) (hn : 1 ≤ (n : ℝ))
    (hσ : σ' ≤ σ) : BaseAt A B β z t σ' := by
  obtain ⟨X, hX, hm, hL⟩ := h
  have he := Real.rpow_le_rpow_of_exponent_le hn (show 1 - σ ≤ 1 - σ' by linarith)
  exact ⟨X, hX, hm.trans he, fun L hl hv => (hL L hl hv).trans he⟩

/-- `Cerny.Pulse.Base.step` at one size with the exponents `a, r, s, τ, k` given. -/
theorem step_at {β g z z' t t' a r s μ α κ τ ρ p : ℝ} {k : ℕ}
    (h : BaseAt A q.B β z t' μ) (hn1 : 1 < n)
    (hB : q.Band A ρ p a (2+3*a)) (hD : q.Band A ρ p a (2+4*a))
    (ha : 0 < a) (hp : 2+9*a ≤ p) (har : a < r) (hra : r < 2*a) (hs : 0 < s)
    (hα : 0 < α) (hM : α * n ≤ A.rank q.B) (hκ : 0 < κ) (hc : A.LargeCongruences κ)
    (hτ : 0 < τ) (hτs : 2*τ ≤ s) (hτa : 5*τ ≤ a) (hτv : g + 8*τ ≤ s + a)
    (hτl : g + 3*τ ≤ 1) (hk : 3 ≤ τ * k)
    (h₁ : 64/α ≤ (n:ℝ)^μ) (h₂ : 128/α ≤ (n:ℝ)^a) (h₃ : 3 ≤ (n:ℝ)^a)
    (h₄ : 2 ≤ (n:ℝ)^(z-(r+z'))) (h₅ : 2 ≤ (n:ℝ)^(t'-t))
    (h₆ : 6 ≤ (n:ℝ)^(t'-(r+(2+3*a)))) (h₇ : 2 ≤ (n:ℝ)^(β-s))
    (hl : 64 * (log n + 1) < (n:ℝ)^a) (hj : 64 * (log n + 1) < (n:ℝ)^(r-a))
    (hlarge : 4 ≤ (n:ℝ)^τ) (hseed : 16 ≤ (n:ℝ)^τ * (α/64)^k) (hcap : 1 ≤ (n:ℝ)^τ * κ) :
    BaseAt A q.B g z' t (min μ τ) := by
  obtain ⟨D, st⟩ := Cerny.Effective.Marker.ready_at (z := z) (z' := z') (t := t) (t' := t')
    (β := β) (μ := μ) hn1 hB hD ha hp har hra hs hα hM h₁ h₂ h₃ h₄ h₅ h₆ h₇ hl hj
  have m : Margins n k s a g (α/64) κ (4*a) τ :=
    ⟨by exact_mod_cast hn1, hτ, hτs, hτa, hτv, hτl, by linarith, hk, hlarge, hseed, hcap⟩
  exact Cerny.Effective.Marker.jump_at h hα hκ hc m st

/-- The number of steps of the amplification. -/
noncomputable def ampN (β₀ g p : ℝ) : ℕ := ⌊18 * (g - β₀) / (p - 2)⌋₊ + 1

/-- The increase of the class exponent at each step. -/
noncomputable def ampDb (β₀ g p : ℝ) : ℝ := (g - β₀) / ampN β₀ g p

/-- The decrease of the list exponent at each step. -/
noncomputable def ampDz (β₀ g p z₀ z' : ℝ) : ℝ := (z₀ - z') / ampN β₀ g p

/-- The decrease of the time exponent at each step. -/
noncomputable def ampDt (β₀ g p t₀ t : ℝ) : ℝ := (t₀ - t) / ampN β₀ g p

/-- The step exponent `a`, the same at every step. -/
noncomputable def ampA (β₀ g p z₀ z' : ℝ) : ℝ :=
  (max 0 (ampDb β₀ g p) + min (ampDz β₀ g p z₀ z') ((p - 2) / 9)) / 2

/-- The step exponent `r`, the same at every step. -/
noncomputable def ampR (β₀ g p z₀ z' : ℝ) : ℝ :=
  (ampA β₀ g p z₀ z' + min (2 * ampA β₀ g p z₀ z') (ampDz β₀ g p z₀ z')) / 2

/-- A lower bound for every step margin of `Cerny.Marker.eventual_margins`. -/
noncomputable def ampTau (β₀ g p z₀ z' : ℝ) : ℝ :=
  min (min β₀ g / 4) (min (ampA β₀ g p z₀ z' / 5)
    (min ((ampA β₀ g p z₀ z' - ampDb β₀ g p) / 16) ((1 - max β₀ g) / 3)))

/-- The exponent of the single size condition. -/
noncomputable def ampLam (β₀ g p z₀ z' t₀ t μ₀ : ℝ) : ℝ :=
  min (min μ₀ (ampTau β₀ g p z₀ z'))
    (min ((ampDz β₀ g p z₀ z' - ampA β₀ g p z₀ z') / 2)
      (min (ampDt β₀ g p t₀ t)
        (min (min (min β₀ g) (ampA β₀ g p z₀ z' - ampDb β₀ g p) / 2)
          (min (ampA β₀ g p z₀ z') (ampDz β₀ g p z₀ z' - ampA β₀ g p z₀ z') / 2))))

/-- Arithmetic of the schedule. -/
theorem amp_facts {β₀ g p z₀ z' t₀ t μ₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1) (hg₀ : 0 < g)
    (hg : g < 1) (hz : z' < z₀) (ht : t < t₀) (hp : 2 < p) (hgap : g - β₀ < z₀ - z')
    (hμ₀ : 0 < μ₀) :
    let N := ampN β₀ g p; let Db := ampDb β₀ g p; let Dz := ampDz β₀ g p z₀ z'
    let Dt := ampDt β₀ g p t₀ t; let a := ampA β₀ g p z₀ z'; let r := ampR β₀ g p z₀ z'
    let τ := ampTau β₀ g p z₀ z'; let l := ampLam β₀ g p z₀ z' t₀ t μ₀
    (0 : ℝ) < N ∧ (N : ℝ) * Db = g - β₀ ∧ (N : ℝ) * Dz = z₀ - z' ∧ (N : ℝ) * Dt = t₀ - t ∧
    Db < (p - 2) / 9 ∧ 0 < Dz ∧ 0 < Dt ∧ Db < a ∧ 0 < a ∧ 9 * a < p - 2 ∧ a < Dz ∧
    a < r ∧ r < 2 * a ∧ r ≤ (a + Dz) / 2 ∧ r - a = min a (Dz - a) / 2 ∧
    0 < τ ∧ τ ≤ min β₀ g / 4 ∧ 5 * τ ≤ a ∧ 16 * τ ≤ a - Db ∧ 3 * τ ≤ 1 - max β₀ g ∧
    0 < l ∧ l ≤ min μ₀ τ ∧ l ≤ (Dz - a) / 2 ∧ l ≤ Dt ∧ l ≤ min (min β₀ g) (a - Db) / 2 ∧
    l ≤ min a (Dz - a) / 2 := by
  intro N Db Dz Dt a r τ l
  have hp2 : 0 < p - 2 := by linarith
  have hN : (0 : ℝ) < N := by unfold N ampN; positivity
  have hNDb : (N : ℝ) * Db = g - β₀ := by unfold Db ampDb; change (N:ℝ) * ((g - β₀) / N) = _; field_simp
  have hNDz : (N : ℝ) * Dz = z₀ - z' := by unfold Dz ampDz; change (N:ℝ) * ((z₀ - z') / N) = _; field_simp
  have hNDt : (N : ℝ) * Dt = t₀ - t := by unfold Dt ampDt; change (N:ℝ) * ((t₀ - t) / N) = _; field_simp
  have hNbig : 18 * (g - β₀) / (p - 2) < N := by
    unfold N ampN; push_cast; exact Nat.lt_floor_add_one _
  have hDb : Db < (p - 2) / 9 := by
    have h1 : 18 * (g - β₀) < N * (p - 2) := by rwa [div_lt_iff₀ hp2] at hNbig
    have h2 : 18 * (N * Db) < N * (p - 2) := by rw [hNDb]; exact h1
    nlinarith
  have hDz : 0 < Dz := by unfold Dz ampDz; exact div_pos (by linarith) hN
  have hDt : 0 < Dt := by unfold Dt ampDt; exact div_pos (by linarith) hN
  have hDbz : Db < Dz := by
    have : N * Db < N * Dz := by rw [hNDb, hNDz]; exact hgap
    exact lt_of_mul_lt_mul_left this hN.le
  have hm0 : 0 < min Dz ((p - 2) / 9) := lt_min hDz (by positivity)
  have hmax : max 0 Db < min Dz ((p - 2) / 9) := max_lt hm0 (lt_min hDbz hDb)
  have ha_def : a = (max 0 Db + min Dz ((p - 2) / 9)) / 2 := rfl
  have hmx0 := le_max_left 0 Db
  have hmx1 := le_max_right 0 Db
  have hmn0 := min_le_left Dz ((p - 2) / 9)
  have hmn1 := min_le_right Dz ((p - 2) / 9)
  have ha : 0 < a := by rw [ha_def]; linarith
  have hDba : Db < a := by rw [ha_def]; linarith
  have ha9 : 9 * a < p - 2 := by rw [ha_def]; linarith
  have haz : a < Dz := by rw [ha_def]; linarith
  have hr_def : r = (a + min (2 * a) Dz) / 2 := rfl
  have hm2 := min_le_left (2 * a) Dz
  have hm3 := min_le_right (2 * a) Dz
  have har : a < r := by
    rw [hr_def]; have : a < min (2 * a) Dz := lt_min (by linarith) haz; linarith
  have hra : r < 2 * a := by rw [hr_def]; linarith
  have hrz : r ≤ (a + Dz) / 2 := by rw [hr_def]; linarith
  have hra' : r - a = min a (Dz - a) / 2 := by
    rw [hr_def]
    rcases le_total (2 * a) Dz with h | h
    · rw [min_eq_left h, min_eq_left (by linarith : a ≤ Dz - a)]; ring
    · rw [min_eq_right h, min_eq_right (by linarith : Dz - a ≤ a)]; ring
  have hτ_def : τ = min (min β₀ g / 4) (min (a / 5) (min ((a - Db) / 16) ((1 - max β₀ g) / 3))) :=
    rfl
  have hmin0 : 0 < min β₀ g := lt_min hβ₀ hg₀
  have hmax1 : max β₀ g < 1 := max_lt hβ₁ hg
  have hτ : 0 < τ := by
    rw [hτ_def]
    exact lt_min (by positivity) (lt_min (by positivity)
      (lt_min (by linarith) (by linarith)))
  have hτ1 : τ ≤ min β₀ g / 4 := by rw [hτ_def]; exact min_le_left _ _
  have hτ2 : 5 * τ ≤ a := by
    have : τ ≤ a / 5 := by rw [hτ_def]; exact (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hτ3 : 16 * τ ≤ a - Db := by
    have : τ ≤ (a - Db) / 16 := by
      rw [hτ_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hτ4 : 3 * τ ≤ 1 - max β₀ g := by
    have : τ ≤ (1 - max β₀ g) / 3 := by
      rw [hτ_def]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  have hl_def : l = min (min μ₀ τ) (min ((Dz - a) / 2) (min Dt
      (min (min (min β₀ g) (a - Db) / 2) (min a (Dz - a) / 2)))) := rfl
  have hl : 0 < l := by
    rw [hl_def]
    refine lt_min (lt_min hμ₀ hτ) (lt_min (by linarith) (lt_min hDt (lt_min ?_ ?_)))
    · have := lt_min hmin0 (sub_pos.mpr hDba); linarith
    · have := lt_min ha (sub_pos.mpr haz); linarith
  refine ⟨hN, hNDb, hNDz, hNDt, hDb, hDz, hDt, hDba, ha, ha9, haz, har, hra, hrz, hra', hτ, hτ1,
    hτ2, hτ3, hτ4, hl, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [hl_def]
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))

/-- Uniform lower bounds for the schedule: if every gap of the input is at least `m₀`, then
`ampA ≥ m₀ (p-2)/38` and `ampTau, ampLam ≥ m₀ (p-2)/608`. -/
theorem amp_lower {β₀ g p z₀ z' t₀ t μ₀ m₀ : ℝ} (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1) (hg₀ : 0 < g)
    (hg : g < 1) (hp : 2 < p) (hp3 : p ≤ 3) (hm₀ : 0 < m₀) (hm1 : m₀ ≤ 1)
    (h₁ : m₀ ≤ z₀ - z') (h₂ : m₀ ≤ (z₀ - z') - (g - β₀)) (h₃ : m₀ ≤ t₀ - t)
    (h₄ : m₀ ≤ min β₀ g) (h₅ : m₀ ≤ 1 - max β₀ g) (h₆ : m₀ ≤ μ₀) :
    m₀ * (p - 2) / 38 ≤ ampA β₀ g p z₀ z' ∧ m₀ * (p - 2) / 608 ≤ ampTau β₀ g p z₀ z' ∧
      m₀ * (p - 2) / 608 ≤ ampLam β₀ g p z₀ z' t₀ t μ₀ := by
  obtain ⟨hN, hNDb, hNDz, hNDt, hDb, hDz, hDt, hDba, ha, ha9, haz, har, hra, hrz, hra', hτ, hτ1,
    hτ2, hτ3, hτ4, hl, hl1, hl2, hl3, hl4, hl5⟩ :=
    amp_facts (z₀ := z₀) (z' := z') (t₀ := t₀) (t := t) (μ₀ := μ₀) hβ₀ hβ₁ hg₀ hg
      (by linarith) (by linarith) hp (by linarith) (by linarith)
  set N := ampN β₀ g p
  set Db := ampDb β₀ g p
  set Dz := ampDz β₀ g p z₀ z'
  set Dt := ampDt β₀ g p t₀ t
  set a := ampA β₀ g p z₀ z'
  set P := p - 2 with hP
  have hP0 : 0 < P := by linarith
  have hP1 : P ≤ 1 := by linarith
  have hgb : g - β₀ < 1 := by linarith
  have hNle : (N : ℝ) ≤ 19 / P := by
    have h1 : (N : ℝ) ≤ max (18 * (g - β₀) / P) 0 + 1 := by
      simp only [N, ampN]; push_cast
      rcases le_total (18 * (g - β₀) / P) 0 with hc | hc
      · rw [Nat.floor_eq_zero.mpr (by linarith), max_eq_right hc]; simp
      · rw [max_eq_left hc]; linarith [Nat.floor_le hc]
    have h2 : max (18 * (g - β₀) / P) 0 ≤ 18 / P := by
      apply max_le _ (by positivity)
      apply div_le_div_of_nonneg_right _ hP0.le; linarith
    have h3 : 1 ≤ 1 / P := by rw [le_div_iff₀ hP0]; linarith
    have h4 : 18 / P + 1 ≤ 19 / P := by
      have : 19 / P = 18 / P + 1 / P := by ring
      linarith
    linarith
  have hdiv : ∀ X : ℝ, 0 ≤ X → X * P / 19 ≤ X / N := by
    intro X hX
    rw [div_le_div_iff₀ (by norm_num) hN]
    have := mul_le_mul_of_nonneg_left hNle (by positivity : 0 ≤ X * P)
    rw [show X * P * (19 / P) = X * 19 by field_simp] at this
    linarith
  have hDzl : m₀ * P / 19 ≤ Dz := by
    have := hdiv (z₀ - z') (by linarith)
    have e : Dz = (z₀ - z') / N := rfl
    rw [e]; refine le_trans ?_ this
    apply div_le_div_of_nonneg_right _ (by norm_num); exact mul_le_mul_of_nonneg_right h₁ hP0.le
  have hDzbl : m₀ * P / 19 ≤ Dz - Db := by
    have := hdiv ((z₀ - z') - (g - β₀)) (by linarith)
    have e : Dz - Db = ((z₀ - z') - (g - β₀)) / N := by
      simp only [Dz, Db, ampDz, ampDb]; ring
    rw [e]; refine le_trans ?_ this
    apply div_le_div_of_nonneg_right _ (by norm_num); exact mul_le_mul_of_nonneg_right h₂ hP0.le
  have hDtl : m₀ * P / 19 ≤ Dt := by
    have := hdiv (t₀ - t) (by linarith)
    have e : Dt = (t₀ - t) / N := rfl
    rw [e]; refine le_trans ?_ this
    apply div_le_div_of_nonneg_right _ (by norm_num); exact mul_le_mul_of_nonneg_right h₃ hP0.le
  have hDb18 : Db < P / 18 := by
    have hNbig : 18 * (g - β₀) / P < N := by
      simp only [N, ampN]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : 18 * (g - β₀) < N * P := by rwa [div_lt_iff₀ hP0] at hNbig
    have h2 : 18 * (N * Db) < N * P := by rw [hNDb]; exact h1
    nlinarith
  have ha_def : a = (max 0 Db + min Dz (P / 9)) / 2 := rfl
  have hmx0 := le_max_left 0 Db
  have hmPP : m₀ * P ≤ P := mul_le_of_le_one_left hP0.le hm1
  have hmPm : m₀ * P ≤ m₀ := mul_le_of_le_one_right hm₀.le hP1
  have hmP0 : 0 ≤ m₀ * P := by positivity
  have hmn : m₀ * P / 19 ≤ min Dz (P / 9) :=
    le_min hDzl (by linarith only [hmPP, hP0])
  have hal : m₀ * P / 38 ≤ a := by rw [ha_def]; linarith only [hmx0, hmn]
  have hadb : m₀ * P / 38 ≤ a - Db := by
    rcases le_total Db 0 with hc | hc
    · linarith only [hc, hal]
    · rw [ha_def, max_eq_right hc]
      have : m₀ * P / 19 ≤ min Dz (P / 9) - Db := by
        rcases le_total Dz (P / 9) with hc' | hc'
        · rw [min_eq_left hc']; linarith only [hDzbl]
        · rw [min_eq_right hc']; linarith only [hmPP, hDb18, hP0]
      linarith only [this]
  have hdza : m₀ * P / 38 ≤ Dz - a := by
    rw [ha_def]
    have hmn' := min_le_left Dz (P / 9)
    rcases le_total Db 0 with hc | hc
    · rw [max_eq_left hc]; linarith only [hmn', hDzl]
    · rw [max_eq_right hc]; linarith only [hmn', hDzbl]
  have hτl : m₀ * P / 608 ≤ ampTau β₀ g p z₀ z' := by
    have hm4 : m₀ * P / 608 ≤ min β₀ g / 4 := by linarith only [hmP0, hm₀, hmPm, h₄]
    have hm3 : m₀ * P / 608 ≤ (1 - max β₀ g) / 3 := by linarith only [hmP0, hm₀, hmPm, h₅]
    exact le_min hm4 (le_min (by linarith only [hmP0, hm₀, hal]) (le_min (by linarith only [hmP0, hm₀, hadb]) hm3))
  refine ⟨hal, hτl, ?_⟩
  refine le_min (le_min (by linarith only [hmP0, hm₀, hmPm, h₆]) hτl) (le_min (by linarith only [hmP0, hm₀, hdza])
    (le_min (by linarith only [hmP0, hm₀, hDtl, hmPP]) (le_min ?_ ?_)))
  · have : m₀ * P / 38 ≤ min (min β₀ g) (a - Db) :=
      le_min (by linarith only [hmP0, hm₀, hmPm, h₄]) hadb
    linarith only [hmP0, hm₀, this]
  · have : m₀ * P / 38 ≤ min a (Dz - a) := le_min hal hdza
    linarith only [hmP0, hm₀, this]

/-- The step exponent is linear in `p - 2`: if the list budget `Z = z₀ - z'` is at least
`m₁` and at least `c (g - β₀)` with `0 < c ≤ 1`, then `ampA ≥ min(m₁, c(p-2)/36)/2`. (With
`N` steps, `Z/N ≥ c(p-2)/36` once `N ≥ 2`, and `Z/N = Z ≥ m₁` when `N = 1`.) -/
theorem ampA_lower {β₀ g p z₀ z' m₁ c : ℝ} (hp : 2 < p) (hz : z' < z₀)
    (hc : 0 < c) (hc1 : c ≤ 1) (hm₁ : m₁ ≤ z₀ - z') (hcz : c * (g - β₀) ≤ z₀ - z') :
    min m₁ (c * (p - 2) / 36) / 2 ≤ ampA β₀ g p z₀ z' := by
  set P := p - 2 with hP
  have hP0 : 0 < P := by linarith
  set N := ampN β₀ g p with hN_def
  set G := g - β₀ with hG
  set Z := z₀ - z' with hZ
  have hZ0 : 0 < Z := by linarith
  have hN0 : (0 : ℝ) < N := by simp only [N, ampN]; positivity
  have hDz : ampDz β₀ g p z₀ z' = Z / N := rfl
  have hDzl : min m₁ (c * P / 36) ≤ ampDz β₀ g p z₀ z' := by
    rw [hDz]
    rcases lt_or_ge (18 * G / P) 1 with h1 | h1
    · have hN1 : N = 1 := by
        simp only [N, ampN]
        rw [Nat.floor_eq_zero.mpr h1]
      rw [hN1, Nat.cast_one, div_one]
      exact (min_le_left _ _).trans hm₁
    · have hNle : (N : ℝ) ≤ 36 * G / P := by
        have h2 : (N : ℝ) ≤ 18 * G / P + 1 := by
          simp only [N, ampN]; push_cast
          linarith [Nat.floor_le (by linarith : (0:ℝ) ≤ 18 * G / P)]
        have : 36 * G / P = 18 * G / P + 18 * G / P := by ring
        linarith
      have hG0 : 0 < G := by
        by_contra h
        have : 18 * G / P ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hP0.le
        linarith
      refine (min_le_right _ _).trans ?_
      rw [le_div_iff₀ hN0]
      calc c * P / 36 * N ≤ c * P / 36 * (36 * G / P) :=
            mul_le_mul_of_nonneg_left hNle (by positivity)
        _ = c * G := by field_simp
        _ ≤ Z := hcz
  have hmx := le_max_left 0 (ampDb β₀ g p)
  have ha : ampA β₀ g p z₀ z' = (max 0 (ampDb β₀ g p) +
      min (ampDz β₀ g p z₀ z') ((p - 2) / 9)) / 2 := rfl
  have hmin : min m₁ (c * P / 36) ≤ min (ampDz β₀ g p z₀ z') (P / 9) := by
    refine le_min hDzl ((min_le_right _ _).trans ?_)
    have : c * P ≤ P := mul_le_of_le_one_left hP0.le hc1
    linarith
  rw [ha]
  linarith

theorem conv_bounds {β₀ g c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    min β₀ g ≤ β₀ + c * (g - β₀) ∧ β₀ + c * (g - β₀) ≤ max β₀ g := by
  rcases le_total β₀ g with h | h
  · rw [min_eq_left h, max_eq_right h]; constructor <;> nlinarith
  · rw [min_eq_right h, max_eq_left h]; constructor <;> nlinarith

/-- `Cerny.Pulse.Base.amplify` at one size, with the explicit schedule. The bands come from the
chart at this size for every `ε ≥ ε₀`; one size condition at the exponent `ampLam` covers all
steps. -/
theorem amplify_at {β₀ g p z₀ z' t₀ t μ₀ α κ ρ ε₀ : ℝ}
    (h : BaseAt A q.B β₀ z₀ t₀ μ₀) (hn1 : 1 < n)
    (hband : ∀ ε h : ℝ, ε₀ ≤ ε → 2 + ε ≤ h → h ≤ p - ε → q.Band A ρ p ε h)
    (hε₀ : ε₀ ≤ ampA β₀ g p z₀ z')
    (hβ₀ : 0 < β₀) (hβ₁ : β₀ < 1) (hg₀ : 0 < g) (hg : g < 1) (hz : z' < z₀) (ht : t < t₀)
    (hpt : p < t) (hp : 2 < p) (hgap : g - β₀ < z₀ - z') (hμ₀ : 0 < μ₀)
    (hα : 0 < α) (hM : α * n ≤ A.rank q.B) (hκ : 0 < κ) (hc : A.LargeCongruences κ)
    (hs₁ : 128 / α ≤ (n:ℝ) ^ ampLam β₀ g p z₀ z' t₀ t μ₀)
    (hs₂ : 6 ≤ (n:ℝ) ^ ampLam β₀ g p z₀ z' t₀ t μ₀)
    (hs₃ : 64 * (log n + 1) < (n:ℝ) ^ ampLam β₀ g p z₀ z' t₀ t μ₀)
    (hs₄ : 1 / κ ≤ (n:ℝ) ^ ampLam β₀ g p z₀ z' t₀ t μ₀)
    (hs₅ : 16 / (α / 64) ^ (⌊3 / ampTau β₀ g p z₀ z'⌋₊ + 1) ≤
      (n:ℝ) ^ ampLam β₀ g p z₀ z' t₀ t μ₀) :
    BaseAt A q.B g z' t (min μ₀ (ampTau β₀ g p z₀ z')) := by
  obtain ⟨hN, hNDb, hNDz, hNDt, hDb, hDz, hDt, hDba, ha, ha9, haz, har, hra, hrz, hra', hτ, hτ1,
    hτ2, hτ3, hτ4, hl, hl1, hl2, hl3, hl4, hl5⟩ :=
    amp_facts (t₀ := t₀) (t := t) hβ₀ hβ₁ hg₀ hg hz ht hp hgap hμ₀
  set N := ampN β₀ g p
  set Db := ampDb β₀ g p
  set Dz := ampDz β₀ g p z₀ z'
  set Dt := ampDt β₀ g p t₀ t
  set a := ampA β₀ g p z₀ z'
  set r := ampR β₀ g p z₀ z'
  set τ := ampTau β₀ g p z₀ z'
  set l := ampLam β₀ g p z₀ z' t₀ t μ₀
  set k := ⌊3 / τ⌋₊ + 1 with hk_def
  set μs := min μ₀ τ
  have hN1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1.le
  have hn1' : (1 : ℝ) < n := by exact_mod_cast hn1
  have up : ∀ e : ℝ, l ≤ e → (n:ℝ) ^ l ≤ (n:ℝ) ^ e :=
    fun e he => Real.rpow_le_rpow_of_exponent_le hN1 he
  have hla : l ≤ a := hl1.trans ((min_le_right _ _).trans (by linarith))
  have hlτ : l ≤ τ := hl1.trans (min_le_right _ _)
  have hμsτ : μs ≤ τ := min_le_right _ _
  have hk : 3 ≤ τ * k := by
    have h1 : 3 / τ < k := by rw [hk_def]; push_cast; exact Nat.lt_floor_add_one _
    rw [div_lt_iff₀ hτ] at h1; linarith
  have hα64 : 0 < (α / 64) ^ k := by positivity
  have hB : q.Band A ρ p a (2+3*a) := hband a _ hε₀ (by linarith) (by linarith)
  have hD : q.Band A ρ p a (2+4*a) := hband a _ hε₀ (by linarith) (by linarith)
  have h128 : 128 / α ≤ (n:ℝ) ^ a := hs₁.trans (up a hla)
  have h64 : 64 / α ≤ (n:ℝ) ^ μs := by
    have : 64 / α ≤ 128 / α := by gcongr; norm_num
    exact this.trans (hs₁.trans (up μs hl1))
  have h3 : 3 ≤ (n:ℝ) ^ a := by linarith [up a hla]
  have hla' : 64 * (log n + 1) < (n:ℝ) ^ a := hs₃.trans_le (up a hla)
  have hj : 64 * (log n + 1) < (n:ℝ) ^ (r - a) := hs₃.trans_le (up _ (by rw [hra']; exact hl5))
  have hlarge : 4 ≤ (n:ℝ) ^ τ := by linarith [up τ hlτ]
  have hseed : 16 ≤ (n:ℝ) ^ τ * (α / 64) ^ k := by
    have := hs₅.trans (up τ hlτ)
    rwa [div_le_iff₀ hα64] at this
  have hcap : 1 ≤ (n:ℝ) ^ τ * κ := by
    have := hs₄.trans (up τ hlτ)
    rwa [div_le_iff₀ hκ] at this
  have hz2 : 2 ≤ (n:ℝ) ^ (Dz - r) := by linarith [up (Dz - r) (by linarith)]
  have ht2 : 2 ≤ (n:ℝ) ^ Dt := by linarith [up Dt hl3]
  have key : ∀ i : ℕ, i ≤ N →
      BaseAt A q.B (β₀ + i * Db) (z₀ - i * Dz) (t₀ - i * Dt) μs := by
    intro i
    induction i with
    | zero => intro _; simpa using h.mono hN1 (min_le_left _ _)
    | succ i ih =>
      intro hi
      have hiN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
      have IH := ih (by omega)
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have hc0 : ∀ j : ℝ, 0 ≤ j → j ≤ N → min β₀ g ≤ β₀ + j * Db ∧ β₀ + j * Db ≤ max β₀ g := by
        intro j hj0 hjN
        have e : j * Db = j / N * (g - β₀) := by rw [← hNDb]; field_simp
        rw [e]
        exact conv_bounds (by positivity) ((div_le_one hN).mpr hjN)
      obtain ⟨hbi0, hbi1⟩ := hc0 i hi0 (by linarith)
      obtain ⟨hbj0, hbj1⟩ := hc0 (i + 1) (by linarith) hiN
      set βi := β₀ + i * Db
      set βj := β₀ + (i + 1) * Db
      have hβji : βj = βi + Db := by simp only [βi, βj]; ring
      set s := (max 0 (βj - a) + βi) / 2 with hs_def
      have hmx0 := le_max_left 0 (βj - a)
      have hmx1 := le_max_right 0 (βj - a)
      have hmin0 : 0 < min β₀ g := lt_min hβ₀ hg₀
      have hs0 : 0 < s := by rw [hs_def]; linarith
      have hτs : 2 * τ ≤ s := by rw [hs_def]; linarith
      have hτv : βj + 8 * τ ≤ s + a := by rw [hs_def]; linarith
      have hτl : βj + 3 * τ ≤ 1 := by linarith
      have hbs : l ≤ βi - s := by
        have hm := min_le_left (min β₀ g) (a - Db)
        have hm' := min_le_right (min β₀ g) (a - Db)
        rw [hs_def]
        rcases le_total (βj - a) 0 with hc | hc
        · rw [max_eq_left hc]; linarith
        · rw [max_eq_right hc]; linarith
      have h7 : 2 ≤ (n:ℝ) ^ (βi - s) := by linarith [up _ hbs]
      have hiDt : ((i : ℝ) + 1) * Dt ≤ N * Dt := mul_le_mul_of_nonneg_right hiN hDt.le
      have e1 : ((i : ℝ) + 1) * Dt = i * Dt + Dt := by ring
      have htj : t ≤ t₀ - (i + 1) * Dt := by linarith
      have h6 : 6 ≤ (n:ℝ) ^ ((t₀ - i * Dt) - (r + (2 + 3 * a))) := by
        have : l ≤ (t₀ - i * Dt) - (r + (2 + 3 * a)) := by linarith
        linarith [up _ this]
      have h4 : 2 ≤ (n:ℝ) ^ ((z₀ - i * Dz) - (r + (z₀ - (i + 1) * Dz))) := by
        rw [show (z₀ - i * Dz) - (r + (z₀ - (i + 1) * Dz)) = Dz - r by ring]; exact hz2
      have h5 : 2 ≤ (n:ℝ) ^ ((t₀ - i * Dt) - (t₀ - (i + 1) * Dt)) := by
        rw [show (t₀ - i * Dt) - (t₀ - (i + 1) * Dt) = Dt by ring]; exact ht2
      have hstep := step_at (β := βi) (g := βj) (z := z₀ - i * Dz) (z' := z₀ - (i + 1) * Dz)
        (t := t₀ - (i + 1) * Dt) (t' := t₀ - i * Dt) (s := s) (k := k)
        IH hn1 hB hD ha (by linarith) har hra hs0 hα hM hκ hc hτ hτs hτ2 hτv hτl hk
        h64 h128 h3 h4 h5 h6 h7 hla' hj hlarge hseed hcap
      rw [min_eq_left hμsτ] at hstep
      push_cast
      exact hstep
  have hfin := key N le_rfl
  rwa [hNDb, hNDz, hNDt, show β₀ + (g - β₀) = g by ring, show z₀ - (z₀ - z') = z' by ring,
    show t₀ - (t₀ - t) = t by ring] at hfin

end Cerny.Effective.Pulse
