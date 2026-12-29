module

public import Cerny.PhaseModelCoverInput
public import Cerny.RowanEntropy

/-! # Model (56). Tensoring total variation with a fixed retained observation -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}

variable {Ω Γ : Type*} [Fintype Ω] [Fintype Γ]

omit [Fintype Ω] [Fintype Γ] in
theorem cons_map (k : ℕ) (f : Ω → Γ) (j : Ω) (x : Fin k → Ω) :
    (fun i => f ((Fin.cons j x : Fin (k+1) → Ω) i)) =
      Fin.cons (f j) (fun i => f (x i)) := by
  funext i
  cases i using Fin.cases <;> simp

theorem repeated (d : FiniteLaw Ω) (u v : Ω → Γ) (J : ℕ)
    (f : (Fin J → Γ) → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    (d.powers J).mean (fun z => f (fun i => v (z i))) ≤
      (d.powers J).mean (fun z => f (fun i => u (z i))) +
        J*(d.transport u).lone (d.transport v) := by
  induction J with
  | zero =>
    have he : ∀ z : Fin 0 → Ω, (fun i => v (z i)) = (fun i => u (z i)) :=
      fun _ => funext fun i => Fin.elim0 i
    simp only [he,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ J ih =>
    rw [d.mean_cons,d.mean_cons]
    simp only [cons_map]
    let g := fun (x : Γ) =>
      (d.powers J).mean (fun z => f (Fin.cons x (fun i => u (z i))))
    have hg (x : Γ) : |g x| ≤ 1 :=
      ((d.powers J).abs_mean_le _).trans ((d.powers J).mean_le fun _ => hf _)
    let e := (d.transport u).lone (d.transport v)
    have he : d.mean (fun x => g (v x)) - d.mean (fun x => g (u x)) ≤ e := by
      have h := Rowan.abs_mean_le_lone (d.transport v) (d.transport u) hg
      rw [d.mean_transport,d.mean_transport,FiniteLaw.lone_comm,one_mul] at h
      exact (le_abs_self _).trans h
    refine (d.mean_mono (g:=fun x => g (v x)+J*e) ?_).trans ?_
    · intro x
      exact ih (fun z => f (Fin.cons (v x) z)) (fun _ => hf _)
    rw [d.mean_add,d.mean_const,Nat.cast_succ]
    change d.mean (fun x => g (v x))+J*e ≤ d.mean (fun x => g (u x)) + (J+1)*e
    linarith only [he]

theorem Insertion.repeated (hi : Insertion A Y a L R ε)
    (J : ℕ) (f : L.Ω → (Fin J → (↥Y → Fin n)) → ℝ)
    (hf : ∀ i x, |f i x| ≤ 1) (h : List ι) (hh : h.length ≤ 2*n) :
    L.law.mean (fun i => (R.law.powers J).mean fun v =>
      f i (fun j => run A Y a L R h i (v j))) ≤
    L.law.mean (fun i => (R.law.powers J).mean fun v =>
      f i (fun j => run A Y a L R [] i (v j))) + J*ε := by
  have hm := L.law.mean_mono fun i =>
    Model.repeated R.law (run A Y a L R [] i) (run A Y a L R h i) J (f i) (hf i)
  rw [L.law.mean_add,L.law.mul_mean] at hm
  exact hm.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hi.left _ hh) (by positivity)))

end Cerny.Model
