module

public import Cerny.PhaseStatProgram
public import Cerny.PhaseStatOptimal
public import Cerny.RecordsObservation

/-!
# S2. One appended observation after a price optimum
-/

@[expose] public section

namespace Cerny.Scale.FullInput

open Cerny.Stat

variable {n H b d d₀ : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {B : List ι}
    {Ω : Type} [Fintype Ω] {α δ : ℝ} {p : FiniteLaw Ω} {W : Ω → List ι}
    (f : FullInput A B H b d d₀ α δ p W)

theorem probe_rank (S : List (List ι)) (v : List ι) :
    let X := run f.program.G S
    f.program.rank (S ++ [[], v ++ B]) ≤ mass (X.law.prod p) (fun i =>
      A.act (A.act (A.fullImage B) (X.word i.1)) ((W i.2 ++ B) ++ v)) := by
  intro X
  rw [Program.rank_append, Draw.imageRank, Draw.mean_append, mass, FiniteLaw.mean_prod]
  change X.mean _ ≤ _
  apply X.law.mean_mono
  intro i
  dsimp only
  rw [f.probe_mean]
  apply p.mean_mono
  intro j
  apply p.mean_le
  intro k
  rw [A.act_append (A.fullImage B) (X.word i), ← List.append_assoc (W j ++ B) v B,
    A.act_append (A.act (A.fullImage B) (X.word i)),
    A.act_append (A.act (A.fullImage B) (X.word i))]
  exact Nat.cast_le.mpr ((A.card_act_le _ _).trans (A.card_act_le _ _))

/-- S2.19. The optimum pays for one observation with two new copies
of the mixer. No extra copy of the whole optimizing list is charged. -/
theorem append_loss {p₀ : ℝ} {S : List (List ι)}
    (h : f.program.Optimal p₀ S) (hp : 0 ≤ p₀) :
    let X := run f.program.G S
    AppendLoss A B b d p₀ X.law (fun i => A.act (A.fullImage B) (X.word i)) p W := by
  intro X v hv
  have hlo := f.probe_rank S v
  have hcomp := h.append (f.allows_probe hv)
  have hc : (charge f.program.b [[], v ++ B] : ℝ) ≤ v.length + 3 * (b:ℝ) := by
    exact_mod_cast f.probe_cost v
  exact (sub_le_sub_left hlo (f.program.rank S)).trans
    (hcomp.trans (mul_le_mul_of_nonneg_left hc hp))

set_option maxHeartbeats 600000 in
/-- S2.20. An independent replay of the optimizing list after a fresh mixer. -/
theorem repeat_loss {p₀ : ℝ} {S : List (List ι)}
    (h : f.program.Optimal p₀ S) :
    let X := run f.program.G S
    let T := fun i => A.act (A.fullImage B) (X.word i)
    mass X.law T - mass ((X.law.prod p).prod X.law)
      (fun i => A.act (T i.1.1) ((W i.1.2 ++ B) ++ X.word i.2)) ≤
      p₀ * ((b:ℝ) + charge b S) := by
  intro X T
  have ha : f.program.Allows ([] :: S) := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp only [DFA.act_nil, Finset.Subset.refl, Nat.sub_self, Nat.zero_le, and_self]
    exact h.allows v hv
  have hi := h.append ha
  rw [charge, List.length_nil, Nat.zero_add, Nat.cast_add, Program.rank_append,
    Draw.imageRank, Draw.mean_append] at hi
  simp only [mean_run_cons, List.nil_append] at hi
  rw [mass, mass, FiniteLaw.mean_prod]
  simp only [FiniteLaw.mean_prod]
  dsimp only [X, T]
  simp only [DFA.act_append, Draw.mean, program] at hi ⊢
  exact hi

end Cerny.Scale.FullInput
