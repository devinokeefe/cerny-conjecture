module

public import Cerny.RowanRecord
public import Cerny.RowanMotion
public import Cerny.RowanShift
public import Cerny.RowanInformation

/-!
# Rowan (8). A record pays for the earlier stopping time

All inequalities are finite. The tangle of thresholds enters only through
the supplied lower bound on the motion and upper bound on the prediction
error.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan.Floor

open Stat Finset Real

variable {ι : Type*} {n C N : ℕ} {A : DFA ι (Fin n)}
    {Y U H : Finset (Fin n)} {G : Draw ι} {p : Fin n → ℝ}
    {c D ρ B u v a s e L E L₀ L₁ : ℝ} (f : Floor A Y U G p C c D ρ)

include f

theorem information_lower (hn : 0 < (n : ℝ)) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hu : u ≤ v)
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hs : 0 ≤ s) (he : e ≤ 1) (he' : 4 * e ≤ s)
    (hgain : 4 * a * (B^2 + B + 1) ≤ s)
    (hmotion : s ≤ c * v - D * (B / Y.card + ρ))
    (herr : B * u + N * ((Y.card : ℝ) * ρ) ≤ e)
    (hmiss : ((H.card : ℝ) + D) / Y.card + ρ ≤ 1 / 8)
    (hr : Recorded (iid G.law N) (terminal A p G B u N) Y H B u L) :
    a*s/4 * (3/4 * time A p G B v N - (1 + 4*log (n+1 : ℝ))) ≤
      L + (2 * log n * (iid G.law N).mean (fun i =>
        ∑ x, over B (terminal A p G B u N i x)) + 1) := by
  obtain ⟨T, ht, Z, r, hZ, hclip, hest⟩ := hr
  let bad := H ∪ (univ \ Y)
  let selected := fun w => ¬marks A p B v w ⊆ bad
  let K := fun y => y ∈ Y ∧ y ∉ H
  have hsel (w : List ι) (_ : marked A p B v w) (hw : selected w) :
      ∃ y, K y ∧ A.pushRow w p y ≤ B ∧
        s ≤ G.law.mean (fun i => |A.pushRow (evolve G i w) p y - A.pushRow w p y|) := by
    obtain ⟨y, hy, hbad⟩ := Finset.not_subset.mp hw
    have hmy := mem_marks.mp hy
    refine ⟨y, ?_, hmy.2.1, hmotion.trans (f.marked_motion w y hmy hv hρ)⟩
    simp only [bad, mem_union, mem_sdiff, mem_univ, true_and, not_or, not_not] at hbad
    exact ⟨hbad.2, hbad.1⟩
  have hi := information G.law (evolve G) (marked A p B u) (fun w => A.pushRow w p)
    (marked A p B v) selected K
    (fun w h => Finset.Nonempty.mono (marks_mono hu w) h) hsel
    (by positivity : 0 ≤ (Y.card : ℝ) * ρ) (fun y w => f.drift w y)
    ha he he' hgain herr [] Z r hclip (fun i y h => hest i y h.1 h.2)
  have ho := outside_visits A bad G (fun x => (f.outside_chance H x).trans hmiss)
    (marks A p B v) (marks_append A f.nonneg B v) N
  have hvis : 3/4 * time A p G B v N - (1 + 4*log (n+1 : ℝ)) ≤
      visits G.law (evolve G) (marked A p B v) (fun w => flag (selected w)) N [] := by
    apply sub_le_iff_le_add'.mpr
    simp only [Fintype.card_fin, show (1:ℝ) - 2 * (1/8) = 3/4 by norm_num] at ho
    exact ho
  refine (mul_le_mul_of_nonneg_left hvis (by positivity : 0 ≤ a*s/4)).trans (hi.trans ?_)
  refine (budget_upper hn _ Z (R := fun i x => over B (terminal A p G B u N i x))
    (fun _ _ => over_nonneg _ _) (fun i x => ?_)).trans (add_le_add hZ le_rfl)
  exact (over_le hB (f.row_nonneg _ _)).trans (f.row_upper _ _)

theorem final_returns (B v : ℝ) (i : Path G.Ω N) :
    A.act Y (finalWord A p G B v N i) ⊆ Y :=
  stop_returns G (fun i => (f.maps i).trans f.subset) (marked A p B v) N [] (by simp) i

theorem early_return {T : ℕ} (ht : T ≤ N)
    (hm : ∀ w : List ι, w.length ≤ C*T → A.act Y w ⊆ Y →
      ∃ y, Mark B v (A.pushRow w p) y) :
    (T : ℝ) ≤ time A p G B v N := by
  apply (iid G.law N).le_mean
  intro i
  apply Nat.cast_le.mpr
  by_contra! ha
  change clock A p G B v N i < T at ha
  obtain ⟨y, hy⟩ := hm _ ((final_length A p G B v f.room i).trans
    (Nat.mul_le_mul_left C ha.le)) (f.final_returns B v i)
  exact (clock_spec A p G B v i).2 (ha.trans_le ht) y hy

theorem recorded (z : Coding A p Y C B u E L₀ L₁)
    (hn : 0 < (n : ℝ)) (hN : 0 < N) (hB : 0 < B) (hu : 1 / (n : ℝ) ≤ u)
    (he : 0 ≤ E) (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁) :
    ∃ H ⊆ Y, (H.card : ℝ) ≤ E ∧
      Recorded (iid G.law N) (terminal A p G B u N) Y H B u
        ((L₀ + L₁ * time A p G B u N) +
          (log 2 + time A p G B u N / N * (n * log (n+1 : ℝ)))) := by
  obtain ⟨H, hH, hE, hr⟩ := z.prior hn hB hu he h₀ h₁ (iid G.law N)
    (finalWord A p G B u N) (clock A p G B u N) (final_length A p G B u f.room)
    (f.final_returns B u) (fun _ => f.row_nonneg _) N
    (fun i hi x _ => (clock_spec A p G B u i).2 hi x)
  refine ⟨H, hH, hE, hr.increase (add_le_add le_rfl (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (cap_rate A p G B u hN) ?_)))⟩
  exact mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by simp))

end Cerny.Rowan.Floor
