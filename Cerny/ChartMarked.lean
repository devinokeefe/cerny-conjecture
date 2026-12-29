module

public import Cerny.ChartHinge

/-!
# Case B, Part 6.4. A common marked output of each draw

For each draw mark one output witnessing overfullness, when such an
output exists. This witness is the same for every translated row in
the floor. Its linearized excess can then be summed over all terms of
the list, with no union bound over terminal labels.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω]
    {A : DFA α σ} {m : σ → ℝ} {X : Finset σ} {k L : ℕ} {τ : ℝ}

theorem TranslateFloor.overfull (f : TranslateFloor A m X k τ L)
    (hk : 1 ≤ k) (ht : τ ≤ 1) (hg : (k : ℝ) * (1 + 2 * τ) ≤ (1 - τ) * (k + 1))
    {v : List α} {y : σ} (hh : k < counts A X v y) :
    f.ts.length * τ ≤
      A.pushRow v (translateSum A m f.ts) y - f.ts.length * (1 + τ) := by
  have hge := hg.trans (mul_le_mul_of_nonneg_left (counts_succ_le hh) (sub_nonneg.mpr ht))
  have h := mul_le_mul_of_nonneg_left hge (Nat.cast_nonneg f.ts.length : 0 ≤ (f.ts.length : ℝ))
  rw [← mul_assoc (f.ts.length : ℝ) (1 - τ), mul_left_comm] at h
  have h' := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr hk : 0 < (k : ℝ))).mp
    (h.trans (f.lower v y))
  linarith only [h']

omit [DecidableEq σ] in
theorem marked_le_gap {x y : σ → ℝ} {z : σ} {P : Prop} (h : P → y z ≤ 1 + τ) :
    flag P * (x z - (1 + τ)) ≤ ∑ t, gap τ (x t) (y t) := by
  have hsingle := Finset.single_le_sum (f := fun t => gap τ (x t) (y t))
    (fun _ _ => gap_nonneg _ _ _) (Finset.mem_univ z)
  apply le_trans _ hsingle
  by_cases hp : P
  · rw [flag_of_true hp, one_mul, gap_of_low (h hp), hinge]
    exact (le_of_eq (by ring)).trans (le_max_right _ _)
  · rw [flag_of_false hp, zero_mul]
    exact gap_nonneg _ _ _

theorem marked_list {d : FiniteLaw Ω} {b : ℝ} {U : Ω → List α}
    {P : Ω → Prop} {z : Ω → σ} (ts : List (List α))
    (h : ∀ t ∈ ts, d.mean (fun i => flag (P i) *
        (A.pushRow (t ++ U i) m (z i) - (1 + τ))) ≤ b) :
    d.mean (fun i => flag (P i) *
      (A.pushRow (U i) (translateSum A m ts) (z i) - ts.length * (1 + τ))) ≤
        ts.length * b := by
  induction ts with
  | nil => simp [translateSum]
  | cons t ts ih =>
    have he (i : Ω) : flag (P i) * (A.pushRow (U i) (translateSum A m (t :: ts))
        (z i) - (t :: ts).length * (1 + τ)) =
        flag (P i) * (A.pushRow (t ++ U i) m (z i) - (1 + τ)) +
        flag (P i) * (A.pushRow (U i) (translateSum A m ts) (z i) - ts.length * (1 + τ)) := by
      rw [translateSum, map_add, Pi.add_apply, DFA.pushRow_append, List.length_cons,
        Nat.cast_add, Nat.cast_one]
      ring
    simp only [he, FiniteLaw.mean_add]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    rw [add_comm _ b]
    exact add_le_add (h t (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem TranslateFloor.probability (f : TranslateFloor A m X k τ L)
    (hk : 1 ≤ k) (ht : τ ≤ 1) (hg : (k : ℝ) * (1 + 2 * τ) ≤ (1 - τ) * (k + 1))
    {d : FiniteLaw Ω} {b : ℝ} {U : Ω → List α} {P : Ω → Prop} {z : Ω → σ}
    (hh : ∀ i, P i → k < counts A X (U i) (z i))
    (h : ∀ t ∈ f.ts, d.mean (fun i => flag (P i) *
        (A.pushRow (t ++ U i) m (z i) - (1 + τ))) ≤ b) :
    τ * d.prob P ≤ b := by
  apply (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr f.pos : 0 < (f.ts.length : ℝ))).mp
  apply le_trans _ (marked_list f.ts h)
  rw [← mul_assoc, FiniteLaw.prob, ← FiniteLaw.mul_mean]
  apply d.mean_mono
  intro i
  by_cases hi : P i
  · rw [flag_of_true hi, mul_one, one_mul]
    exact f.overfull hk ht hg (hh i hi)
  · rw [flag_of_false hi, mul_zero, zero_mul]

end Cerny.Chart
