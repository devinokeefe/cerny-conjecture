module

public import Cerny.CorrectionClip
public import Cerny.PhaseStatRun

/-!
# S2(8)–(12). Exposing a deterministic program from its right end

At a fixed suffix the next random word is fresh. The one-step account
therefore averages over the current suffix and composes with all
previous steps. The initial draw on the empty suffix is deterministic.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse.Band

open Cerny.Stat

variable {σ ι : Type*} [Fintype σ] {G : Draw ι}
    {S : List (List ι)} {h b : ℝ}

theorem mean_cons (G : Draw ι) (v : List ι) (S : List (List ι)) (f : List ι → ℝ) :
    (run G (v :: S)).mean f =
      (run G S).mean (fun w => G.mean (fun g => f ((v ++ g) ++ w))) := by
  rw [mean_run_cons]
  exact G.mean_comm _ (fun g w => f ((v ++ g) ++ w))

theorem process (f : List ι → σ → ℝ) (F : List ι → σ → σ → ℝ)
    (hs : ∀ v ∈ S, ∀ s : List ι,
      Account h b (f s) (fun x => G.mean (fun g => f ((v ++ g) ++ s) x))
        (F s) (fun x y => G.mean (fun g => F ((v ++ g) ++ s) x y))) :
    Account h (S.length * b) (f []) (fun x => (run G S).mean (fun w => f w x))
      (F []) (fun x y => (run G S).mean (fun w => F w x y)) := by
  induction S with
  | nil =>
    simpa only [List.length_nil, Nat.cast_zero, zero_mul, run, Draw.mean_pure]
      using Account.refl h (f []) (F [])
  | cons v S ih =>
    have hi := ih fun w hw => hs w (List.mem_cons_of_mem _ hw)
    have ha := Account.mean (run G S).law
      (fun i => hs v List.mem_cons_self ((run G S).word i))
    have he : Account h b (fun x => (run G S).mean (fun w => f w x))
        (fun x => (run G (v :: S)).mean (fun w => f w x))
        (fun x y => (run G S).mean (fun w => F w x y))
        (fun x y => (run G (v :: S)).mean (fun w => F w x y)) := by
      simp only [mean_cons]
      exact ha
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact hi.trans he

/-- S2(8). Bounds are uniform in every fixed exposed suffix. -/
structure Approximate (G : Draw ι) (S : List (List ι)) (d d₀ δ : ℝ)
    (X N : List ι → σ → ℝ) : Prop where
  drift : ∀ v ∈ S, ∀ s x, G.mean (fun g => X ((v ++ g) ++ s) x) - X s x ≤ δ
  nonneg : ∀ s x, 0 ≤ X s x
  integral : ∀ s x, ∃ k : ℕ, N s x = k
  close : ∀ s, (∑ x, |X s x - N s x|) ≤ 2 * d₀
  step : ∀ v ∈ S, ∀ s i,
    (∑ x, |N ((v ++ G.word i) ++ s) x - N s x|) ≤ 2 * (d + d₀)

def clip (j : ℕ) (X : List ι → σ → ℝ) (s : List ι) (x : σ) := min (X s x) j

def capacity (d θ : ℝ) := 2 * (8 * d / θ^2) / θ

theorem Approximate.account {d d₀ δ θ : ℝ} {X N : List ι → σ → ℝ}
    (z : Approximate G S d d₀ δ X N) (j : ℕ)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) (hδ : 0 ≤ δ) (hd : 0 ≤ d) (he : d₀ ≤ d) :
    Account (capacity d θ) (S.length * allowance j δ)
      (fun x => F j θ (clip j X [] x))
      (fun x => (run G S).mean (fun w => F j θ (clip j X w x)))
      (fun x y => pair j θ (clip j X [] x) (clip j X [] y))
      (fun x y => (run G S).mean (fun w => pair j θ (clip j X w x) (clip j X w y))) := by
  apply process (fun w x => F j θ (clip j X w x))
    (fun w x y => pair j θ (clip j X w x) (clip j X w y))
  intro v hv s
  refine step_account G.law (X := clip j X s)
    (Y := fun i => clip j X ((v ++ G.word i) ++ s)) hθ hθ' ?_ ?_ hδ ?_ ?_ ?_
  · exact fun x => le_min (z.nonneg s x) (Nat.cast_nonneg _)
  · exact fun _ => min_le_right _ _
  · intro x
    exact clipped_drift G.law hδ (z.drift v hv s x) j
  · positivity
  · intro i
    exact clipped_count j hθ he (z.integral s) (z.close s) (z.close _) (z.step v hv s i)

end Cerny.Sparse.Band
