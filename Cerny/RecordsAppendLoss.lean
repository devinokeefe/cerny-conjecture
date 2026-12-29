module

public import Cerny.RecordsObservation

/-!
# S2. Transfer of the append price to an independent suffix

Every suffix used in the observation has the same deterministic
image inclusion. This lets one use a single admissibility test
before averaging.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale

open Cerny.Stat

universe u

variable {n b d L : ℕ} {ι : Type u} {Ω Λ Ξ : Type}
    [Fintype Ω] [Fintype Λ] [Fintype Ξ]
    {A : DFA ι (Fin n)} {B h : List ι} {p : ℝ}
    {t : FiniteLaw Ω} {T : Ω → Finset (Fin n)} {a : FiniteLaw Ξ}
    {W : Ξ → List ι}

theorem mean_last (t : FiniteLaw Ω) (a : FiniteLaw Ξ) (e : FiniteLaw Λ)
    (f : Ω → Ξ → Λ → ℝ) :
    (t.prod (a.prod e)).mean (fun i => f i.1 i.2.1 i.2.2) =
      e.mean (fun k => (t.prod a).mean (fun i => f i.1 i.2 k)) := by
  simp only [FiniteLaw.mean_prod]
  rw [e.mean_comm t]
  apply congrArg t.mean
  funext i
  exact a.mean_comm e (f i)

theorem AppendLoss.lift (z : AppendLoss A B b d p t T a W)
    (hp : 0 ≤ p) (e : FiniteLaw Λ) (S : Λ → List ι)
    (hs : ∀ j, (S j).length ≤ L)
    (hx : ∀ j, A.fullImage h ⊆ A.act (A.fullImage B) (S j))
    (w : List ι) (hw : A.rank B - A.rank (h ++ w ++ B) ≤ d) :
    mass t T - mass (t.prod (a.prod e)) (fun i =>
      A.act (T i.1) (((W i.2.1 ++ B) ++ S i.2.2) ++ w)) ≤
      p * ((L + 3 * (b : ℝ)) + w.length) := by
  let f := fun i j k => ((A.act (T i) (((W j ++ B) ++ S k) ++ w)).card : ℝ)
  change mass t T - (t.prod (a.prod e)).mean (fun i => f i.1 i.2.1 i.2.2) ≤ _
  rw [mean_last t a e f, ← e.mean_const (mass t T), ← e.mean_sub]
  apply e.mean_le
  intro k
  have hfit : A.rank B - (A.act (A.fullImage B) (S k ++ w ++ B)).card ≤ d := by
    have hc := Finset.card_le_card (A.act_mono (A.act_mono (hx k) w) B)
    rw [DFA.rank, DFA.rank, DFA.fullImage_append, DFA.fullImage_append] at hw
    rw [DFA.act_append, DFA.act_append]
    rw [DFA.rank]
    omega
  have hlen : ((S k).length : ℝ) ≤ L := Nat.cast_le.mpr (hs k)
  have hstep := z (S k ++ w) hfit
  rw [List.length_append, Nat.cast_add] at hstep
  have hc : p * (((S k).length : ℝ) + w.length + 3 * (b : ℝ)) ≤
      p * ((L + 3 * (b : ℝ)) + w.length) :=
    mul_le_mul_of_nonneg_left (by linarith only [hlen]) hp
  simpa only [mass, f, List.append_assoc] using hstep.trans hc

end Cerny.Scale
