module

public import Cerny.RowanPrior

/-!
# Rowan (7). Recording a stopped row

The motion assumptions are not used here. The only conditions on
the paths are a cost bound and the absence of marks before the cap.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Finset Real Stat

variable {n C : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {p : Fin n → ℝ} {Y : Finset (Fin n)} {B u E L₀ L₁ : ℝ}

theorem Recorded.increase {Ω : Type} [Fintype Ω] {d : FiniteLaw Ω}
    {P : Ω → Fin n → ℝ} {H : Finset (Fin n)}
    (z : Recorded d P Y H B u L₀) (h : L₀ ≤ L₁) :
    Recorded d P Y H B u L₁ := by
  obtain ⟨T, ht, a, f, he, hf, ha⟩ := z
  exact ⟨T, ht, a, f, he.trans h, hf, ha⟩

theorem Coding.prior (z : Coding A p Y C B u E L₀ L₁)
    (hn : 0 < (n : ℝ)) (hB : 0 < B) (hu : 1 / (n : ℝ) ≤ u)
    (he : 0 ≤ E) (h₀ : 0 ≤ L₀) (h₁ : 0 ≤ L₁)
    {Ω : Type} [Fintype Ω] (d : FiniteLaw Ω) (w : Ω → List ι) (l : Ω → ℕ)
    (hl : ∀ i, (w i).length ≤ C * l i) (hr : ∀ i, A.act Y (w i) ⊆ Y)
    (hp : ∀ i x, 0 ≤ A.pushRow (w i) p x) (N : ℕ)
    (hc : ∀ i, l i < N → ∀ x ∈ Y, ¬ Mark B u (A.pushRow (w i) p) x) :
    ∃ H ⊆ Y, (H.card : ℝ) ≤ E ∧ Recorded d (fun i => A.pushRow (w i) p)
      Y H B u ((L₀ + L₁ * d.mean (fun i => (l i : ℝ))) +
        (log 2 + d.prob (fun i => N ≤ l i) * (n * log (n+1 : ℝ)))) := by
  classical
  by_cases h : ∃ i, l i < N
  · obtain ⟨i₀, hi⟩ := h
    let g := fun i => if l i < N then i else i₀
    have hcost (i : Ω) : (w (g i)).length ≤ C * l i := by
      apply (hl _).trans
      apply Nat.mul_le_mul_left
      unfold g
      split <;> omega
    have hm (i : Ω) : l (g i) < N := by
      unfold g
      split <;> assumption
    obtain ⟨H, hH, hh, T, ht, a, f, hA, hf, hf'⟩ :=
      z Ω d (fun i => w (g i)) l hcost (fun i => hr _) (fun i => hc (g i) (hm i))
    refine ⟨H, hH, hh, record_grid d _ Y H hn hB hu hp (fun i => N ≤ l i)
      a f hA hf ?_⟩
    intro i hni y hy hy'
    simpa only [g, ite_eq_left (lt_of_not_ge hni)] using hf' i y hy hy'
  · have hA : (d.transport (fun _ => ())).entropy ≤
        L₀ + L₁ * d.mean (fun i => (l i : ℝ)) := by
      have hn := (d.transport (fun _ => ())).entropy_le_log_card univ univ_nonempty
        (fun _ _ => mem_univ _)
      have he' : (d.transport (fun _ => ())).entropy ≤ 0 := by simpa using hn
      exact he'.trans (add_nonneg h₀ (mul_nonneg h₁ (d.mean_nonneg fun _ => Nat.cast_nonneg _)))
    refine ⟨∅, empty_subset _, by simpa using he, record_grid d _ Y ∅ hn hB hu hp
      (fun i => N ≤ l i) (fun _ => ()) (fun _ _ => 0) hA (fun _ _ => ⟨le_rfl, hB.le⟩) ?_⟩
    intro i hni
    exact (h ⟨i, lt_of_not_ge hni⟩).elim

theorem stop_returns (G : Draw ι) (h : ∀ i, A.act Y (G.word i) ⊆ Y)
    (a : List ι → Prop) (N : ℕ) (w : List ι) (hw : A.act Y w ⊆ Y)
    (z : Path G.Ω N) : A.act Y (stop (evolve G) a N w z).2 ⊆ Y := by
  induction N generalizing w with
  | zero => exact hw
  | succ N ih =>
    by_cases hx : a w
    · rw [stop_on (evolve G) a hx]
      apply ih _ _ z.2
      rw [evolve, A.act_append]
      exact (A.act_mono (h z.1) w).trans hw
    · rw [stop_off (evolve G) a hx]
      exact hw

theorem cap_rate (A : DFA ι (Fin n)) (p : Fin n → ℝ) (G : Draw ι) (B u : ℝ)
    {N : ℕ} (hN : 0 < N) :
    (iid G.law N).prob (fun i => N ≤ clock A p G B u N i) ≤ time A p G B u N / N := by
  rw [le_div_iff₀ (Nat.cast_pos.mpr hN), ← clock_mean, FiniteLaw.prob, ← FiniteLaw.mean_mul]
  apply FiniteLaw.mean_mono
  intro i
  by_cases hi : N ≤ clock A p G B u N i
  · rw [flag_of_true hi, one_mul]
    exact Nat.cast_le.mpr hi
  · rw [flag_of_false hi, zero_mul]
    exact Nat.cast_nonneg _

end Cerny.Rowan
