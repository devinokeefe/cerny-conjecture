module

public import Cerny.ChartUniform
public import Cerny.ChartCompare

/-!
# Case B, Part 6.3. Comparing the two returned images

For a mixer V and return word a, every input law after Va is close
to uniform X. After appending w this compares the w-image of uniform X
to uniform R. Both error terms are explicit.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α σ Ω : Type*} [Fintype σ] [Fintype Ω]

theorem wordLaw_suffix (A : DFA α σ) (d : FiniteLaw Ω) (V : Ω → List α)
    (a : List α) (b : FiniteLaw σ) :
    (A.wordLaw d V b).transport (fun x => A.evalFrom x a) =
      A.wordLaw d (fun i => V i ++ a) b := by
  apply FiniteLaw.eq_of_wt_eq
  funext y
  simp only [FiniteLaw.wt_transport, DFA.mean_wordLaw, DFA.wt_wordLaw, DFA.evalFrom_of_append]

theorem Mixer.suffix {A : DFA α σ} {d : FiniteLaw Ω} {V : Ω → List α} {ε : ℝ}
    (h : Mixer A d V ε) (a : List α) : Mixer A d (fun i => V i ++ a) ε := by
  intro x y
  have hl := (outputLaw A d V x).lone_transport (outputLaw A d V y)
    (fun z => A.evalFrom z a)
  simpa only [outputLaw, FiniteLaw.transport_transport, DFA.evalFrom_of_append]
    using hl.trans (h x y)

variable [DecidableEq σ] {A : DFA α σ} {d : FiniteLaw Ω} {V : Ω → List α}
  {a w : List α} {ε D E : ℝ}

theorem Mixer.return_near (h : Mixer A d V ε) (b : FiniteLaw σ)
    (hX : ∀ i, (A.rank a : ℝ) - A.rank (a ++ (V i ++ a)) ≤ D) :
    (A.wordLaw d (fun i => V i ++ a) b).lone
      (FiniteLaw.uniformOn (A.fullImage a) (A.fullImage_nonempty a)) ≤ ε + 2 * D / A.rank a := by
  let X := FiniteLaw.uniformOn (A.fullImage a) (A.fullImage_nonempty a)
  have hret := uniform_return d (fun i => V i ++ a) (A.fullImage_nonempty a) (A := A)
    (D := D)
    (fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (V i) a))
    (fun i => by simpa only [DFA.rank, DFA.fullImage_append] using hX i)
  exact (FiniteLaw.lone_triangle _ _ _).trans
    (add_le_add ((h.suffix a).inputs b X) hret)

theorem Mixer.return_to_return (h : Mixer A d V ε)
    (hX : ∀ i, (A.rank a : ℝ) - A.rank (a ++ (V i ++ a)) ≤ D)
    (hR : ∀ i, (A.rank w : ℝ) - A.rank (w ++ (V i ++ a ++ w)) ≤ E) :
    ((FiniteLaw.uniformOn (A.fullImage a) (A.fullImage_nonempty a)).transport
      (fun x => A.evalFrom x w)).lone
      (FiniteLaw.uniformOn (A.fullImage w) (A.fullImage_nonempty w)) ≤
        ε + 2 * D / A.rank a + 2 * E / A.rank w := by
  let R := FiniteLaw.uniformOn (A.fullImage w) (A.fullImage_nonempty w)
  let X := FiniteLaw.uniformOn (A.fullImage a) (A.fullImage_nonempty a)
  let b := A.wordLaw d (fun i => V i ++ a) R
  have hclose : X.lone b ≤ ε + 2 * D / A.rank a :=
    (FiniteLaw.lone_comm _ _).trans_le (h.return_near R hX)
  have hpush := (X.lone_transport b (fun x => A.evalFrom x w)).trans hclose
  unfold b at hpush
  rw [wordLaw_suffix] at hpush
  have hret := uniform_return d (fun i => V i ++ a ++ w) (A.fullImage_nonempty w) (A := A)
    (D := E)
    (fun i => (A.act_subset_fullImage _ _).trans (A.fullImage_append_subset (V i ++ a) w))
    (fun i => by simpa only [DFA.rank, DFA.fullImage_append] using hR i)
  exact (FiniteLaw.lone_triangle _ _ _).trans (add_le_add hpush hret)

end Cerny
