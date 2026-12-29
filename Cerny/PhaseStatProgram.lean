module

public import Cerny.PhaseStatLegal
public import Cerny.RecordsFullInput

/-!
# S2. The admissible command list program on the common chart
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale.FullInput

open Cerny.Stat

variable {n H b d d₀ : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {B : List ι}
    {Ω : Type} [Fintype Ω] {α δ : ℝ} {p : FiniteLaw Ω} {W : Ω → List ι}
    (f : FullInput A B H b d d₀ α δ p W)

include f

lemma selector_length : B.length ≤ b := by
  obtain ⟨i⟩ := p.exists_sample
  exact (Nat.le_add_left _ _).trans (f.cost i)

lemma access_positive : 0 < b := by
  have hn := A.card_pos
  rw [Fintype.card_fin] at hn
  exact (pow_pos hn 2).trans_le f.base

/-- One copy of the given mixer followed by the chart word. -/
def program : Program A (A.fullImage B) where
  G := ⟨Ω, inferInstance, p, fun i => W i ++ B⟩
  b := b
  d := d
  base := f.access_positive
  nonempty := A.fullImage_nonempty B
  returns := by
    intro i
    change A.act (A.fullImage B) (W i ++ B) ⊆ A.fullImage B
    rw [DFA.act_append]
    exact A.act_subset_fullImage _ _
  short := by
    intro i
    change (W i ++ B).length ≤ b
    rw [List.length_append]
    exact f.cost i

theorem allows_probe {v : List ι}
    (hv : A.rank B - (A.act (A.fullImage B) (v ++ B)).card ≤ d) :
    f.program.Allows [[], v ++ B] := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simp only [DFA.act_nil, Finset.Subset.refl, Nat.sub_self, Nat.zero_le, and_self]
  · refine ⟨?_, hv⟩
    rw [DFA.act_append]
    exact A.act_subset_fullImage _ _

theorem probe_cost (v : List ι) :
    charge f.program.b [[], v ++ B] ≤ v.length + 3 * b := by
  change charge b [[], v ++ B] ≤ _
  simp only [charge, List.length_nil, List.length_append]
  have := f.selector_length
  omega

theorem probe_mean (v : List ι) (F : List ι → ℝ) :
    (run f.program.G [[], v ++ B]).mean F =
      p.mean (fun i => p.mean (fun j => F (((W i ++ B) ++ (v ++ B)) ++ (W j ++ B)))) := by
  rw [mean_run_cons]
  simp only [run, Draw.mean_append, Draw.mean_pure, List.nil_append,
    List.append_nil, List.append_assoc]
  simp only [program, Draw.mean, List.append_assoc]
  rfl

end Cerny.Scale.FullInput
