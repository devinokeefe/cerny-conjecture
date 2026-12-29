module

public import Cerny.RecordsEnvelope

/-!
# S1. Pointwise selection for bounded monotone loss curves

First extract on the rational observations. A second countable
extraction includes every discontinuity of their monotone envelope.
The resulting subsequence has a limit at every real exponent.
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Cerny.Scale

variable {F : ℕ → ℝ → ℝ}

theorem select_countable {σ : Type} [Countable σ] (p : σ → ℝ)
    (hb : ∀ j t, F j t ∈ Set.Icc (0:ℝ) 1) :
    ∃ φ : ℕ → ℕ, ∃ y : σ → ℝ, StrictMono φ ∧
      ∀ x, Tendsto (fun j => F (φ j) (p x)) atTop (𝓝 (y x)) := by
  let X := fun j x => F j (p x)
  have hx (j : ℕ) : X j ∈ Set.Icc (0 : σ → ℝ) 1 :=
    ⟨fun x => (hb j _).1, fun x => (hb j _).2⟩
  obtain ⟨y, _, φ, hφ, hy⟩ := isCompact_Icc.tendsto_subseq hx
  exact ⟨φ, y, hφ, fun x => tendsto_pi_nhds.mp hy x⟩

def below (y : ℚ → ℝ) (t : ℝ) : Set ℝ := y '' {q : ℚ | (q:ℝ) < t}

def leftLimit (y : ℚ → ℝ) (t : ℝ) : ℝ := sSup (below y t)

variable {y : ℚ → ℝ}

theorem below_nonempty (y : ℚ → ℝ) (t : ℝ) : (below y t).Nonempty := by
  obtain ⟨q, hq⟩ := exists_rat_lt t
  exact ⟨y q, q, hq, rfl⟩

theorem below_bdd (hy : ∀ q, y q ≤ 1) (t : ℝ) : BddAbove (below y t) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  exact hy q

theorem leftLimit_mono (hy : ∀ q, y q ≤ 1) : Monotone (leftLimit y) := by
  intro a b hab
  apply csSup_le (below_nonempty y a)
  rintro _ ⟨q, hq, rfl⟩
  exact le_csSup (below_bdd hy b) ⟨q, lt_of_lt_of_le hq hab, rfl⟩

theorem squeeze_at (hf : ∀ j, Monotone (F j)) (hy : ∀ q, y q ≤ 1)
    (hc : ∀ q : ℚ, Tendsto (fun j => F j q) atTop (𝓝 (y q))) {t : ℝ}
    (ht : ContinuousAt (leftLimit y) t) :
    Tendsto (fun j => F j t) atTop (𝓝 (leftLimit y t)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨q, hq, hqa⟩ : ∃ q : ℚ, (q:ℝ) < t ∧ a < y q := by
      by_contra! hn
      apply not_le_of_gt ha
      apply csSup_le (below_nonempty y t)
      rintro _ ⟨q, hq, rfl⟩
      exact hn q hq
    filter_upwards [(hc q).eventually (lt_mem_nhds hqa)] with j hj
    exact hj.trans_le (hf j hq.le)
  intro b hb
  have hlt : ∀ᶠ u in 𝓝[>] t, leftLimit y u < b :=
    (ht.tendsto.eventually (gt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  have hgt : ∀ᶠ u in 𝓝[>] t, t < u := self_mem_nhdsWithin
  obtain ⟨u, hu, hub⟩ := (hgt.and hlt).exists
  obtain ⟨q, htq, hqu⟩ := exists_rat_btwn hu
  have hqb : y q < b := (le_csSup (below_bdd hy u) ⟨q, hqu, rfl⟩).trans_lt hub
  filter_upwards [(hc q).eventually (gt_mem_nhds hqb)] with j hj
  exact (hf j htq.le).trans_lt hj

/-- Bounded monotone real functions admit one subsequence converging
at every real argument, including exceptional arguments. -/
theorem monotone_selection (hf : ∀ j, Monotone (F j))
    (hb : ∀ j t, F j t ∈ Set.Icc (0:ℝ) 1) :
    ∃ i : ℕ → ℕ, ∃ α : ℝ → ℝ, StrictMono i ∧ Monotone α ∧
      ∀ t, Tendsto (fun j => F (i j) t) atTop (𝓝 (α t)) := by
  obtain ⟨φ, y, hφ, hy⟩ := select_countable (fun t : ℚ => (t:ℝ)) hb
  have hu (q : ℚ) : y q ≤ 1 :=
    le_of_tendsto (hy q) (Eventually.of_forall fun j => (hb _ _).2)
  let D := {t : ℝ | ¬ContinuousAt (leftLimit y) t}
  have hd : D.Countable := (leftLimit_mono hu).countable_not_continuousAt
  let : Countable D := hd.to_subtype
  obtain ⟨ψ, z, hψ, hz⟩ := select_countable (F := fun j => F (φ j)) (fun t : D => t.val)
    (fun j t => hb _ _)
  have hall (t : ℝ) : ∃ a, Tendsto (fun j => F ((φ ∘ ψ) j) t) atTop (𝓝 a) := by
    by_cases ht : ContinuousAt (leftLimit y) t
    · exact ⟨_, (squeeze_at (F := fun j => F (φ j)) (fun j => hf _) hu hy ht).comp
        hψ.tendsto_atTop⟩
    exact ⟨_, hz ⟨t, ht⟩⟩
  choose α hα using hall
  refine ⟨_, α, hφ.comp hψ, ?_, hα⟩
  intro a b hab
  exact le_of_tendsto_of_tendsto' (hα a) (hα b) (fun j => hf _ hab)

end Cerny.Scale
