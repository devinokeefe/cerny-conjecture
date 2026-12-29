module

public import Cerny.ChartFloor

/-!
# Case B, Part 6.3. The exact physical cap

Every translated row in the floor remains bounded by one after the
allowed suffixes, by protection of R. Integrality upgrades the resulting
bound to the exact cap k.
-/

@[expose] public section

noncomputable section

namespace Cerny.Chart

variable {α σ Ω : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {X R : Finset σ} {v : List α} {y : σ} {k H L T : ℕ} {τ : ℝ}

theorem counts_succ_le (h : k < counts A X v y) :
    (k : ℝ) + 1 ≤ counts A X v y := by
  have he : counts A X v y = ((A.hits X v {y}).card : ℝ) := by
    rw [counts_apply, ← A.sum_flag_hits]
    simp only [Finset.mem_singleton]
  rw [he] at h ⊢
  exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp h)

variable [Fintype Ω] {d : FiniteLaw Ω} {W : Ω → List α}

theorem meanCounts_nonneg (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω)
    (W : Ω → List α) (x : σ) : 0 ≤ meanCounts A R d W x :=
  d.mean_nonneg fun i => counts_nonneg A R (W i) x

theorem push_meanCounts (A : DFA α σ) (R : Finset σ) (d : FiniteLaw Ω)
    (W : Ω → List α) (v : List α) :
    A.pushRow v (meanCounts A R d W) = meanCounts A R d (fun i => W i ++ v) := by
  funext y
  simp only [meanCounts, counts, DFA.pushRow_append]
  simp only [DFA.pushRow_apply, meanCounts, counts]
  rw [d.mean_sum Finset.univ (fun x i =>
    if A.evalFrom x v = y then ∑ z, if A.evalFrom z (W i) = x then setRow R z else 0 else 0)]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : A.evalFrom x v = y <;> simp [h]

theorem push_meanCounts_le (hp : A.Protected R H)
    (hW : ∀ i, (W i).length + v.length ≤ H) (y : σ) :
    A.pushRow v (meanCounts A R d W) y ≤ 1 := by
  rw [push_meanCounts]
  apply d.mean_le
  intro i
  have hi := hp (W i ++ v) (by simpa only [List.length_append] using hW i)
  rw [counts, push_setRow_of_inj hi, setRow]
  split <;> simp

theorem push_translateSum_le {m : σ → ℝ} (ts : List (List α))
    (h : ∀ t ∈ ts, A.pushRow (t ++ v) m y ≤ 1) :
    A.pushRow v (translateSum A m ts) y ≤ ts.length := by
  induction ts with
  | nil => simp [translateSum]
  | cons t ts ih =>
    simp only [translateSum, map_add, Pi.add_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (ts.length : ℝ), ← DFA.pushRow_append]
    exact add_le_add (h t (by simp)) (ih (fun u hu => h u (by simp [hu])))

theorem TranslateFloor.cap (h : TranslateFloor A (meanCounts A R d W) X k τ L)
    (hp : A.Protected R H) (hW : ∀ i, (W i).length ≤ T)
    (hv : T + L + v.length ≤ H) (hτ : τ ≤ 1)
    (hg : (k : ℝ) < (1 - τ) * (k + 1)) (y : σ) :
    counts A X v y ≤ k := by
  have hsum : A.pushRow v (translateSum A (meanCounts A R d W) h.ts) y ≤ h.ts.length := by
    apply push_translateSum_le
    intro t ht
    apply push_meanCounts_le hp
    intro i
    rw [List.length_append]
    have := h.short t ht
    specialize hW i
    omega
  by_contra! hgt
  have ha := (h.lower v y).trans (mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg k))
  rw [mul_assoc, mul_comm (k : ℝ)] at ha
  have hb := (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr h.pos : 0 < (h.ts.length : ℝ))).mp ha
  exact not_lt_of_ge ((mul_le_mul_of_nonneg_left (counts_succ_le hgt) (sub_nonneg.mpr hτ)).trans hb) hg

end Cerny.Chart
