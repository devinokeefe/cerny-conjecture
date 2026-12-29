module

public import Cerny.ModelSeen
public import Cerny.ModelUpper
public import Cerny.PhaseModelFix

/-!
# Common linear model (56). A single set of sample states

Only fits that fail despite a retained antecedent enter the exceptional
sample count. Missing antecedents are charged once by the insertion law.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n J H d M : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {a : List ι} {L R : Draw ι}
    {W : Submodule ℚ (Fin n → ℚ)} {C α ε e δ : ℝ}

theorem exchange {Ω Λ : Type*} [Fintype Ω] [Fintype Λ]
    (p : FiniteLaw Ω) (d : FiniteLaw Λ) (P : Ω → Λ → Prop) {b : ℝ}
    (h : ∀ j, p.prob (fun i => P i j) ≤ b) :
    p.mean (fun i => d.prob (P i)) ≤ b := by
  unfold FiniteLaw.prob
  rw [p.mean_comm]
  exact d.mean_le h

theorem projected_mean {Ω : Type*} [Fintype Ω] (p : FiniteLaw Ω) (f : Ω → ℝ)
    {t : ℝ} (ht : 0 ≤ t) (hf : ∀ i, 0 ≤ f i)
    (h : p.prob (fun i => f i < 3*t/4) ≤ 1/3) : t/2 ≤ p.mean f := by
  have hu (i) : 3*t/4 - (3*t/4)*flag (f i < 3*t/4) ≤ f i := by
    by_cases hi : f i < 3*t/4
    · simpa [hi] using hf i
    simpa [hi] using not_lt.mp hi
  apply le_trans _ (p.mean_mono hu)
  rw [p.mean_sub,p.mean_const,p.mul_mean]
  unfold FiniteLaw.prob at h
  linarith only [mul_le_mul_of_nonneg_left h ht]

theorem Frame.choose (f : Frame A Y a W L R H d C α ε)
    (hn : 4 ≤ n) (hd : (d:ℝ) ≤ α/2*n) (hC : 16*C*d ≤ n)
    (hw : 16*(n:ℝ)^3*(1-1/(2*C*finrank ℚ W))^M < 1)
    (he0 : 0 ≤ e)
    (he : (2*((J:ℝ)+1)+(J+2:ℝ)*(2*((J:ℝ)+1)+1))*d ≤ e*n)
    (hδ : 4/α*(4*e/α+((J:ℝ)+1)*ε) + 1/n ≤ δ) :
    ∃ I : Finset (Fin n), I.card ≤ M ∧
      Interpolated A W I R.law (fun j => R.word j ++ a) J δ ∧
      (finrank ℚ W:ℝ)/2 ≤ R.law.mean (fun j =>
        (projRank W (A.act I (R.word j ++ a)):ℝ)) := by
  let _ : NeZero n := ⟨by omega⟩
  let p := sampling n M
  let q := R.law.powers (J+1)
  let w (j) := R.word j ++ a
  let I (z : Fin M → Fin n) := univ.image z
  let P z (j : R.Ω) := (projRank W (A.act (I z) (w j)):ℝ) < 3*(finrank ℚ W:ℝ)/4
  let D (x : Fin n) (v : Fin (J+1) → R.Ω) := Seen A Y a W L R C e x v
  let Q x z v := D x v ∧ ¬Fits A W (I z) (w ∘ v) x
  have hw' : 16*(n:ℝ)^2*rate C W M < 1 := by
    unfold rate
    convert hw using 1
    ring
  have hp : p.mean (fun z => R.law.prob (P z)) ≤ rate C W M :=
    exchange p R.law P (f.project hC M)
  have h₀ : 0 ≤ rate C W M :=
    (p.mean_nonneg (fun _ => R.law.prob_nonneg _)).trans hp
  have hq (x) : p.mean (fun z => q.prob (Q x z)) ≤ rate C W M := by
    apply exchange p q (Q x)
    intro v
    by_cases hv : D x v
    · exact (p.prob_mono (fun _ hz => hz.2)).trans (f.seen_fit he hv M)
    simpa [Q,hv,FiniteLaw.prob] using h₀
  obtain ⟨z,hz,hfits⟩ := fix_sample p _ _ hn hw' (fun _ => R.law.prob_nonneg _)
    (fun _ _ => q.prob_nonneg _) hp hq
  refine ⟨I z,card_image_le.trans (by simp),?_,projected_mean R.law _
    (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) hz⟩
  intro x
  have he' : (2*((J+1:ℕ):ℝ)+(((J+1:ℕ):ℝ)+1)*(2*((J+1:ℕ):ℝ)+1))*d ≤ e*n := by
    push_cast
    convert he using 1
    ring
  have hh := f.unseen hd he0 he' x
  rw [Nat.cast_add,Nat.cast_one] at hh
  refine le_trans ?_ ((add_le_add hh (hfits x)).trans hδ)
  apply le_trans _ (q.prob_or_le (fun v => ¬D x v) (Q x z))
  exact q.prob_mono fun v hn => or_iff_not_imp_left.mpr fun hm => ⟨not_not.mp hm,hn⟩

end Cerny.Model
