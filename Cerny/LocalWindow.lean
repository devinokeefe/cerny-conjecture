module

public import Cerny.LocalInput
public import Mathlib.Data.Finset.Max

/-!
# Part 9. A price minimized through the actual comparison horizon

The minimizer is chosen with a real length cutoff. A simultaneous
upper bound on the rank surplus and the charge of the chosen word
leaves room for both orders of concatenation.
-/

@[expose] public section

noncomputable section

namespace Cerny.Local

variable {ι : Type*} {n : ℕ} (A : DFA ι (Fin n))

structure Window (p H : ℝ) (w : List ι) : Prop where
  feasible : (w.length : ℝ) ≤ H
  minimal : ∀ v : List ι, (v.length : ℝ) ≤ H →
    (A.rank w : ℝ) + p * w.length ≤ A.rank v + p * v.length

variable {p H s : ℝ}

theorem exists_window (hp : 0 ≤ p) (hH : 0 ≤ H) :
    ∃ w : List ι, Window A p H w := by
  let I := Finset.range (⌊H⌋₊ + 1)
  have hx (a : ℕ) : a ∈ I ↔ a ≤ ⌊H⌋₊ := Finset.mem_range.trans Nat.lt_succ_iff
  let c (a : ℕ) := (A.minRank a : ℝ) + p * a
  obtain ⟨a, ha, hmin⟩ := I.exists_min_image c ⟨0, (hx _).mpr (Nat.zero_le _)⟩
  obtain ⟨w, hw, he⟩ := A.exists_minRank a
  have hl := hw.trans ((hx a).mp ha)
  refine ⟨w, (Nat.cast_le.mpr hl).trans (Nat.floor_le hH), ?_⟩
  intro v hv
  rw [he]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hw) hp)).trans
  exact (hmin v.length ((hx _).mpr (Nat.le_floor hv))).trans
    (add_le_add (Nat.cast_le.mpr (A.minRank_le le_rfl)) le_rfl)

variable {A} {w : List ι} (h : Window A p H w)

include h

theorem Window.surplus_nonneg : 0 ≤ (A.rank w : ℝ) - A.minRank ⌊H⌋₊ :=
  sub_nonneg.mpr (Nat.cast_le.mpr (A.minRank_le (Nat.le_floor h.feasible)))

theorem Window.compare (hp : 0 ≤ p) (hs : 0 ≤ s) (hs' : s ≤ H) :
    (A.rank w : ℝ) - A.minRank ⌊H⌋₊ + p * w.length ≤
    (A.minRank ⌊s⌋₊ : ℝ) - A.minRank ⌊H⌋₊ + p * s := by
  obtain ⟨v, hv, he⟩ := A.exists_minRank ⌊s⌋₊
  have hl := (Nat.cast_le.mpr hv).trans (Nat.floor_le hs)
  have hmin := h.minimal v (hl.trans hs')
  rw [he] at hmin
  linarith only [hmin, mul_le_mul_of_nonneg_left hl hp]

theorem Window.rank_loss (v : List ι) (hfit : (w.length : ℝ) + v.length ≤ H) :
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ p * v.length ∧
    (A.rank w : ℝ) - A.rank (v ++ w) ≤ p * v.length ∧
    (A.rank w : ℝ) - A.rank (w ++ v) ≤ (A.rank w : ℝ) - A.minRank ⌊H⌋₊ := by
  have ha : ((w ++ v).length : ℝ) ≤ H := by
    simpa only [List.length_append, Nat.cast_add] using hfit
  have hb : ((v ++ w).length : ℝ) ≤ H := by
    rw [List.length_append, Nat.cast_add, add_comm]
    exact hfit
  have ha' := h.minimal _ ha
  have hb' := h.minimal _ hb
  simp only [List.length_append, Nat.cast_add, mul_add] at ha' hb'
  exact ⟨by linarith only [ha'], by linarith only [hb'],
    sub_le_sub_left (Nat.cast_le.mpr (A.minRank_le (Nat.le_floor ha))) _⟩

theorem Window.fits (hp : 0 < p)
    (hs : (A.rank w : ℝ) - A.minRank ⌊H⌋₊ + p * w.length + 4 ≤ p * H / 2)
    {v : List ι}
    (hv : p * v.length ≤ (A.rank w : ℝ) - A.minRank ⌊H⌋₊ + p * w.length + 4) :
    (w.length : ℝ) + v.length ≤ H := by
  apply (mul_le_mul_iff_right₀ hp).mp
  linarith only [hs, hv, h.surplus_nonneg]

end Cerny.Local
