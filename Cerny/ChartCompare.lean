module

public import Cerny.ChartAmplify

/-!
# Case B, Part 6.3. From a one-state mixer to row comparison

A final random route smooths the output law by at least 1/n² at every
coordinate, at cost at most n letters. The preceding mixing error is
therefore absorbed in the factor 1/2. This gives the exact hypothesis
of Part 1.5.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α σ Ω : Type*} [Fintype σ] [Fintype Ω]

theorem wordLaw_eq (A : DFA α σ) (d : FiniteLaw Ω) (G : Ω → List α) (a : FiniteLaw σ) :
    A.wordLaw d G a = a.mixture (outputLaw A d G) := by
  apply FiniteLaw.eq_of_wt_eq
  funext x
  simp only [DFA.wt_wordLaw, FiniteLaw.wt_mixture, outputLaw, FiniteLaw.wt_transport]
  exact d.mean_comm a _

variable {A : DFA α σ} {d : FiniteLaw Ω} {G : Ω → List α} {ε : ℝ}

theorem Mixer.inputs (h : Mixer A d G ε) (a b : FiniteLaw σ) :
    (A.wordLaw d G a).lone (A.wordLaw d G b) ≤ ε := by
  rw [wordLaw_eq, wordLaw_eq]
  exact h.law_to_law _ _

theorem Mixer.input (h : Mixer A d G ε) (x : σ) (a : FiniteLaw σ) :
    (outputLaw A d G x).lone (A.wordLaw d G a) ≤ ε := by
  rw [wordLaw_eq]
  exact h.one_to_law _ _

theorem smoothing_routes (h : A.StronglyConnected) :
    ∃ (e : FiniteLaw (σ × σ)) (W : σ × σ → List α),
      (∀ i, (W i).length ≤ Fintype.card σ) ∧
      ∀ (a : FiniteLaw σ) (y : σ),
        1 / (Fintype.card σ : ℝ) ^ 2 ≤ (A.wordLaw e W a).wt y := by
  classical
  let _ : Nonempty σ := ⟨A.start⟩
  let e : FiniteLaw (σ × σ) := FiniteLaw.uniformOn Finset.univ Finset.univ_nonempty
  choose W hW hl using fun i : σ × σ => h.short_route i.1 i.2
  refine ⟨e, W, fun i => (hl i).trans (Nat.sub_le _ _), ?_⟩
  intro a y
  rw [wordLaw_eq, FiniteLaw.wt_mixture]
  apply a.le_mean
  intro x
  have he : A.evalFrom x (W (x, y)) = y := hW (x, y)
  have hs := Finset.single_le_sum
    (f := fun i => e.wt i * flag (A.evalFrom x (W i) = y))
    (fun i _ => mul_nonneg (e.nonneg i) (flag_nonneg _)) (Finset.mem_univ (x, y))
  apply le_trans _ hs
  simp [e, FiniteLaw.uniformOn, he, sq, one_div]

/-- A factor-1/2 comparison simultaneously at every coordinate. -/
theorem HasMixer.wordComparison {T : ℕ} (hm : HasMixer A T ε)
    (hc : A.StronglyConnected) (hε : ε ≤ 1 / (Fintype.card σ : ℝ) ^ 2) :
    A.WordComparison (T + Fintype.card σ) (1 / 2) := by
  obtain ⟨I, hI, d, G, hg, hd⟩ := hm
  obtain ⟨e, W, hw, hs⟩ := smoothing_routes hc
  intro a b
  let V (i : I × (σ × σ)) := G i.1 ++ W i.2
  refine ⟨I × (σ × σ), inferInstance, d.prod e, V, ?_, ?_⟩
  · intro i
    unfold V
    rw [List.length_append]
    exact Nat.add_le_add (hg _) (hw _)
  intro y
  have hmix : Mixer A (d.prod e) V ε := hd.append e W
  have hdiff := (le_abs_self _).trans
    (((A.wordLaw (d.prod e) V b).abs_wt_sub_le_lone _ y).trans (hmix.inputs b a))
  have hlow : ε ≤ (A.wordLaw (d.prod e) V a).wt y := by
    unfold V
    rw [DFA.wt_wordLaw_append]
    exact hε.trans (hs _ y)
  linarith only [hdiff, hlow]

end Cerny
