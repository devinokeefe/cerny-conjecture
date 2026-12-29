module

public import Cerny.PhaseColumnPrice
public import Cerny.PhaseGroupTest

/-!
# B.3.6. The price bound for the common terminal in Test II
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists.CompressionData

open Game

variable {α : Type*} {n H j W : ℕ} {A : DFA α (Fin n)} {d w : List α}
    {P E θ : ℝ} {U : Budget A (A.fullImage w) d H j} (h : CompressionData U P E θ)

include h

theorem test_two (hw : 1 + P / (n : ℝ) ^ 2 * w.length ≤ E)
    (hW : W + U.J ≤ limit n θ)
    (hl : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 2 * limit n θ)) :
    Nonempty (GroupTest A (A.fullImage w) d H j W U.energy (2 * E)) := by
  have hw' : P / (n : ℝ) ^ 2 * w.length ≤ 21 * E ^ 2 := by nlinarith [h.one]
  apply U.group_test (h.cap hw' hl) (h.final_cap hw' hl)
  intro v hv a ha
  have hd := h.d32.len
  have hd' := hd.trans (h.shorter (by norm_num))
  have hg : (v ++ a).length ≤ limit n θ := by rw [List.length_append]; omega
  have hn : 1 ≤ (n : ℝ) := by
    have h' := A.card_pos
    rw [Fintype.card_fin] at h'
    exact_mod_cast h'
  have hx := DFA.short_price_of_scale hn h.pos (by norm_num : (4:ℝ) ≤ 32)
    h.large h.nonneg h.smallP hd hg
  apply (hl _ ?_).trans
  · simp only [List.length_append, Nat.cast_add] at hx ⊢
    linarith
  · simp only [List.length_append]
    omega

end Cerny.Phase.Lists.CompressionData
