module

public import Cerny.CorrectionLedger
public import Cerny.CodePartition

/-!
# Case B, Parts 6–8. Connecting the joint chart to the finite argument

Choose L = 5B for the short shifts in the correction argument,
leaving the medium chart horizon available for the history tests.
-/

@[expose] public section
noncomputable section

namespace Cerny.Chart.Seed

open Margin

universe u

variable {s α e ξ θ₀ θ p E : ℝ} {N n K : ℕ}
    {ι : Type u} {Ω : Type} [Fintype Ω] {A : DFA ι (Fin n)} {w : List ι}
    {d : FiniteLaw Ω} {W : Ω → List ι}
    (q : Seed A (A.fullImage w) d W α θ₀ θ e ξ p E)

theorem mixer_length (i : Ω) : (W i).length ≤ 5 * q.physical.B := by
  have := q.physical.cover
  have hw := q.short i
  omega

theorem lengths {Ξ Γ : Type} [Fintype Γ] {H : Ξ → List ι} {G : Γ → List ι}
    (g : FiniteLaw Γ)
    (hl : ∀ i j, (H i).length + insertionBudget n θ + (G j).length ≤ mapBudget n θ) :
    ReturnLengths (fun i => W i ++ q.physical.a) G H (insertionBudget n θ)
      (5 * q.physical.B) := by
  have hu : ∀ i, (W i ++ q.physical.a).length ≤ 2 * q.physical.B := by
    intro i
    rw [List.length_append]
    have h₁ := (q.short i).trans q.physical.cover
    have h₂ := q.physical.len
    omega
  have hm := q.length
  have hb := q.physical.cover
  constructor
  · intro i
    exact (hu i).trans (by omega)
  · intro i
    obtain ⟨j⟩ := g.exists_sample
    have := hl i j
    omega
  · intro j i l
    have h₁ := hl i l.1
    have h₂ := hu j
    have h₃ := hu l.2
    simp only [pairedWord, List.length_append] at h₂ h₃ ⊢
    omega

theorem protect (hp : 0 ≤ p) (hc : p * protectionBudget n θ₀ < 1) :
    p * ((q.physical.L + 5 * q.physical.B : ℕ) : ℝ) < 1 := by
  have hL := q.physical.short
  have hT := q.physical.room
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) hp).trans_lt hc

theorem effort (hp : 0 ≤ p) (hc : p * protectionBudget n θ₀ < 1) (hE : E ≤ s)
    (v : List ι) (hv : v.length ≤ q.physical.L) (i : Ω) :
    (A.rank q.terminal.ℓ : ℝ) - A.rank w +
      2 * (p * (v ++ W i ++ q.terminal.ℓ).length) ≤ 9 * s := by
  have hu := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.add_le_add hv (q.mixer_length i))) hp).trans_lt (q.protect hp hc)
  have hr : (A.rank q.terminal.ℓ : ℝ) - A.rank w ≤ 3 * E :=
    (abs_le.mp q.terminal.rank).2
  rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
  rw [Nat.cast_add] at hu
  linarith only [hu, hr, q.terminal.effort, hE]

theorem protection : A.Protected (A.fullImage w) (q.physical.L + 5 * q.physical.B) := by
  have hL := q.physical.short
  have hT := q.physical.room
  exact q.protected_set.mono (by omega)

/-- B7.0.4. For a local price inequality only the displayed shifts
of the terminal test are used. -/
theorem masks (hp : 0 ≤ p) (hc : p * protectionBudget n θ₀ < 1) (hE : E ≤ s)
    (hloss : ∀ v : List ι, v.length ≤ q.physical.L → ∀ i,
      (A.rank w : ℝ) - A.rank (w ++ (v ++ W i ++ q.terminal.ℓ)) ≤
        p * (v ++ W i ++ q.terminal.ℓ).length) (K : ℕ) :
    MaskConditions (Cells.physical A W q.terminal.ℓ (q.terminal.retain K)) q.physical.X
      (History A (setRow (A.fullImage w)) q.physical.X q.physical.L) (9 * s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨v, _, rfl⟩ := hb.witness
    exact IntegralRow.push _ _ (setRow_integral _)
  · intro b hb
    have hx := support_subset_iff.mp hb.support
    obtain ⟨v, hv, rfl⟩ := hb.witness
    have hu := setRow_unit (A.act (A.fullImage w) v)
    rw [push_setRow_of_inj (q.protection v (hv.trans (Nat.le_add_right _ _)))] at hx ⊢
    exact ⟨hu.nonneg, hu.le_one, hx⟩
  · intro b hb i
    obtain ⟨v, hv, rfl⟩ := hb.witness
    refine (Cells.physical_defect W (q.terminal.sub K) (A.fullImage w) v i).trans ?_
    have h := q.effort hp hc hE v hv i
    have hr := hloss v hv i
    rw [DFA.rank, DFA.rank, DFA.fullImage_append] at hr
    unfold DFA.rank at h ⊢
    linarith only [hr, h]

theorem loss (z : Ledger s α e ξ θ₀ N n K) (v : List ι)
    (hv : v.length ≤ 5 * q.physical.B) :
    q.physical.X.card - (A.act q.physical.X v).card ≤ rounded s (N-1000) := by
  have hu := q.physical.stable v (hv.trans (Nat.mul_le_mul_left _ q.physical.short))
  have ht := hu.trans ((z.base.cardinal.div z.stable).le
    (rounded_low z.base.two (N-1000)) le_rfl)
  rw [Nat.sub_le_iff_le_add]
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_add]
  exact sub_le_iff_le_add.mp ht

theorem retained (z : Ledger s α e ξ θ₀ N n K) (hE : Up s 1 E)
    (hd : α * n ≤ A.rank w) :
    ∃ χ : ℝ, 3 / 4 ≤ χ ∧ ((q.terminal.retain K).card : ℝ) = A.rank w * χ ∧
      (Cells.physical A W q.terminal.ℓ (q.terminal.retain K)).Retention d χ (s ^ (-1000 : ℤ)) := by
  have hr := z.density.rank z.base hd
  have hu := (q.terminal.bounds z.density.Kpos (z.density.fee z.base).pos).1
  rw [Fintype.card_fin] at hu
  have hχ := z.density.fraction z.base hd hE hu
  have he := (mul_div_cancel₀ (((q.terminal.retain K).card):ℝ) hr.pos.ne').symm
  refine ⟨_, hχ, he, ?_⟩
  exact retention (A.fullImage_nonempty w) (q.terminal.sub K) q.mixer q.terminal.defect
    ((by norm_num : (0:ℝ) < 3 / 4).trans_le hχ) he (z.base.retained hr hE z.mixing)

end Cerny.Chart.Seed
