module

public import Cerny.PulseEdit

/-!
# L. Coding short physical actions after a common random suffix
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Stat Real Finset

variable {n T : ℕ} {ι κ Ω : Type*} [Fintype κ] [Fintype Ω]
    {A : DFA ι (Fin n)} {Y : Finset (Fin n)} {U : Draw ι}
    {C : List ι → κ} {L : ℝ}

theorem code_bound
    (h : ∀ f g : List ι, f.length ≤ T → g.length ≤ T → C f = C g →
      U.mean (fun v => ((Y.filter fun x =>
        A.evalFrom x (f++v) ≠ A.evalFrom x (g++v)).card : ℝ)) ≤ L)
    (d : FiniteLaw Ω) (f : Ω → List ι) (hf : ∀ i, (f i).length ≤ T) :
    U.mean (fun v => (d.transport
      (fun i (x : ↥Y) => A.evalFrom x.val (f i ++ v))).entropy) ≤
      log (Fintype.card κ) + 2 + 4*L*log (n+1 : ℝ) := by
  classical
  let _ : Nonempty κ := ⟨C []⟩
  let b (k : κ) := if h : ∃ i, C (f i) = k then f h.choose else []
  have hb (i : Ω) : (b (C (f i))).length ≤ T ∧ C (f i) = C (b (C (f i))) := by
    have hi : ∃ j, C (f j) = C (f i) := ⟨i, rfl⟩
    unfold b
    rw [dite_eq_left hi]
    exact ⟨hf _, hi.choose_spec.symm⟩
  let g (i : Ω) := b (C (f i))
  let dist (i : Ω) (v : List ι) : ℝ :=
    ((Y.filter fun x => A.evalFrom x (f i ++ v) ≠ A.evalFrom x (g i ++ v)).card : ℝ)
  have hL := d.mean_le (f := fun i => U.mean (dist i))
    (fun i => h (f i) (g i) (hf i) (hb i).1 (hb i).2)
  have hnn : 0 ≤ L := le_trans (d.mean_nonneg
    (fun i => U.law.mean_nonneg (fun j => Nat.cast_nonneg _))) hL
  have hn : 0 < n := by simpa using A.card_pos
  have hi (v : List ι) :
      (d.transport (fun i (x : ↥Y) => A.evalFrom x.val (f i ++ v))).entropy ≤
        1 + 2 * log (4*n : ℝ) * d.mean (fun i => dist i v) + log (Fintype.card κ) := by
    apply image_cost hn Y d (fun i => C (f i))
      (fun i x => A.evalFrom x (f i ++ v)) (fun i x => A.evalFrom x (g i ++ v))
    intro i j he
    unfold g
    rw [he]
  apply (U.mean_mono hi).trans
  unfold Draw.mean at hL ⊢
  rw [U.law.mean_add, U.law.mean_const, U.law.mean_add,
    U.law.mean_const, U.law.mul_mean, U.law.mean_comm d]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hlog : log (4*(n:ℝ)) ≤ 2*log (n+1 : ℝ) := by
    rw [two_mul, ← log_mul (by positivity) (by positivity)]
    exact log_le_log (by positivity) (by nlinarith only [sq_nonneg ((n:ℝ)-1)])
  have hpos := Rowan.log_four_ge hn
  linarith only [mul_le_mul_of_nonneg_left hL
    (show 0 ≤ log (4*(n:ℝ)) by linarith only [hpos]),
    mul_le_mul_of_nonneg_right hlog hnn]

end Cerny.Pulse
