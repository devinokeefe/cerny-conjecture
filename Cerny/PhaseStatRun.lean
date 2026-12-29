module

public import Cerny.PhaseDraw

/-!
# S2. Deterministic lists with independent random returns

The list of commands is fixed. Each one is followed by an independent
copy of G. The integer charge uses the same upper bound b for every
realized mixer word.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

variable {ι σ : Type*} [DecidableEq σ]

def run (G : Draw ι) : List (List ι) → Draw ι
  | [] => Draw.pure []
  | v :: S => ((Draw.pure v).append G).append (run G S)

def charge (b : ℕ) : List (List ι) → ℕ
  | [] => 0
  | v :: S => (v.length + b) + charge b S

variable {b : ℕ}

theorem charge_append (b : ℕ) (S T : List (List ι)) :
    charge b (S ++ T) = charge b S + charge b T := by
  induction S with
  | nil => simp [charge]
  | cons v S ih => simp only [List.cons_append, charge, ih, Nat.add_assoc]

theorem count_le_charge (hb : 0 < b) (S : List (List ι)) : S.length ≤ charge b S := by
  induction S with
  | nil => simp
  | cons v S ih =>
    rw [List.length_cons, charge]
    omega

theorem mean_run_cons (G : Draw ι) (v : List ι) (S : List (List ι)) (f : List ι → ℝ) :
    (run G (v :: S)).mean f = G.mean (fun g => (run G S).mean (fun w => f ((v ++ g) ++ w))) := by
  simp only [run, Draw.mean_append, Draw.mean_pure]

/-- S2.13. The suffix is independent of all draws in the prefix. -/
theorem mean_run_append (G : Draw ι) (S T : List (List ι)) (f : List ι → ℝ) :
    (run G (S ++ T)).mean f =
      (run G S).mean (fun v => (run G T).mean (fun w => f (v ++ w))) := by
  induction S generalizing f with
  | nil => simp only [List.nil_append, run, Draw.mean_pure]
  | cons v S ih =>
    rw [List.cons_append, mean_run_cons, mean_run_cons]
    simp only [ih, List.append_assoc]

structure Program (A : DFA ι σ) (R : Finset σ) where
  G : Draw ι
  b : ℕ
  d : ℕ
  base : 0 < b
  nonempty : R.Nonempty
  returns : G.Returns A R
  short : ∀ i, (G.word i).length ≤ b

namespace Program

variable {A : DFA ι σ} {R : Finset σ} (M : Program A R)

def Allows (S : List (List ι)) : Prop :=
  ∀ v ∈ S, A.act R v ⊆ R ∧ R.card - (A.act R v).card ≤ M.d

theorem allows_nil : M.Allows [] := by intro v hv; simp at hv

theorem Allows.append {M : Program A R} {S T : List (List ι)}
    (hs : M.Allows S) (ht : M.Allows T) : M.Allows (S ++ T) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (hs v) (ht v)

theorem run_returns {S : List (List ι)} (hs : M.Allows S) : (run M.G S).Returns A R := by
  induction S with
  | nil =>
    intro _
    change A.act R [] ⊆ R
    rw [DFA.act_nil]
  | cons v S ih =>
    have hv : (Draw.pure v).Returns A R := fun _ => (hs v List.mem_cons_self).1
    exact (hv.append M.returns).append (ih fun w hw => hs w (List.mem_cons_of_mem _ hw))

theorem run_length (S : List (List ι)) (i : (run M.G S).Ω) :
    ((run M.G S).word i).length ≤ charge M.b S := by
  induction S with
  | nil => exact Nat.zero_le _
  | cons v S ih =>
    rcases i with ⟨⟨_, j⟩, k⟩
    change ((v ++ M.G.word j) ++ (run M.G S).word k).length ≤ _
    rw [List.length_append, List.length_append, charge]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (M.short j)) (ih k)

end Program

end Cerny.Stat
