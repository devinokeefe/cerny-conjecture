module

public import Cerny.FanTree

/-!
# Case B, Part 5.6. Exact packet incidence and compression estimates

We work with the optimal covering law scaled by its total weight.
Upper bounds on a predecessor set follow from a single command
compressing that entire set.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {a b x : σ} {t H u m n L H₀ : ℕ} {p : Packing A L Finset.univ}
    {S C : Finset σ} {μ : σ → ℝ}

/-- B5.6.1. Feasible mass cannot exceed the number of images of
the set under any one short word. -/
theorem Feasible.image_bound (hm : Feasible A H₀ μ) {v : List α}
    (hv : v.length ≤ H₀) (X : Finset σ) :
    (∑ x ∈ X, μ x) ≤ (A.act X v).card := by
  have hp := hm.push (by simpa using hv : v.length + 0 ≤ H₀)
  have hsub : X ⊆ Finset.univ.filter (fun x => A.evalFrom x v ∈ A.act X v) :=
    fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.mem_act.mpr ⟨x, hx, rfl⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hm.nonneg _)).trans ?_
  rw [← push_on]
  simpa using Finset.sum_le_sum (s := A.act X v) (fun x _ => hp.point x)

/-- B5.6.2. One compressed predecessor occupies at most n units of
feasible mass, where n is the reverse packet size. -/
theorem Supply.pred_mass (h : Supply A b a t H u n) (hc : Cell A L C)
    (hm : Feasible A H₀ μ) (hl : L ≤ H) (hu : L + u ≤ H₀) :
    (∑ x ∈ pred A a b (t + 2 * H) C, μ x) ≤ n := by
  obtain ⟨v, hv, he⟩ := h.pred_card hc hl
  exact (hm.image_bound (hv.trans hu) _).trans (Nat.cast_le.mpr he)

/-- Weighted cover mass of the cells meeting a specified star. -/
def contact (p : Packing A L Finset.univ) (a b : σ) (t : ℕ) (x : σ) : ℝ :=
  p.value * p.boxes.prob (fun C => x ∈ pred A a b t C.body)

/-- B5.6.3. A protected packet is met with weight exactly its size. -/
theorem Packet.hit (p : Packing A L Finset.univ) (h : Packet A a b t H m x S)
    (hl : L ≤ H) : p.value * p.boxes.prob (fun C => Hits S C.body) = m := by
  have he (C : Boxes A L) : flag (Hits S C.body) = ∑ x ∈ C.body, setRow S x :=
    (hit_sum (h.safe.mono hl) C.cell).symm
  unfold FiniteLaw.prob
  simp only [he]
  rw [p.integrate (Finset.subset_univ _), sum_setRow, h.size]

theorem Packet.cover_miss (h : Packet A a b t H m x S)
    (p : Packing A L Finset.univ) (hl : L ≤ H) :
    p.value * p.boxes.prob (fun C => x ∈ pred A a b t C.body ∧ ¬Hits S C.body) =
      contact p a b t x - m := by
  have he (C : Boxes A L) :
      flag (x ∈ pred A a b t C.body ∧ ¬Hits S C.body) =
        flag (x ∈ pred A a b t C.body) - flag (Hits S C.body) := by
    by_cases hh : Hits S C.body
    · obtain ⟨y, hy, hy'⟩ := hh
      have hmem : x ∈ pred A a b t C.body :=
        mem_pred.mpr ⟨y, hy, h.targets hy'⟩
      have hh : Hits S C.body := ⟨y, hy, hy'⟩
      simp [hh, hmem]
    · simp [hh]
  unfold contact FiniteLaw.prob
  simp only [he]
  rw [FiniteLaw.mean_sub, mul_sub]
  exact congrArg (_ - ·) (h.hit p hl)

theorem Supply.packet_at (h : Supply A a b t H u m) (hu : u ≤ H) (x : σ) :
    ∃ S, Packet A a b (t + 2 * H) H m x S := by
  obtain ⟨S, hs⟩ := h.packets x
  exact ⟨S, hs.mono (by omega) (by omega)⟩

theorem Supply.contact_ge (h : Supply A a b t H u m) (p : Packing A L Finset.univ)
    (hu : u ≤ H) (hl : L ≤ H) (x : σ) : (m : ℝ) ≤ contact p a b (t + 2 * H) x := by
  obtain ⟨S, hs⟩ := h.packet_at hu x
  apply sub_nonneg.mp
  rw [← hs.cover_miss p hl]
  exact mul_nonneg p.nonneg (p.boxes.prob_nonneg _)

/-- B5.6.4. Sum contact weights over all roots against a feasible row. -/
theorem Supply.contact_sum (h : Supply A b a t H u n) (p : Packing A L Finset.univ)
    (hm : Feasible A H₀ μ) (hl : L ≤ H) (hu : L + u ≤ H₀) :
    (∑ x, μ x * contact p a b (t + 2 * H) x) ≤ p.value * n := by
  let f (x : σ) (C : Boxes A L) := μ x * flag (x ∈ pred A a b (t + 2 * H) C.body)
  have he (x : σ) : μ x * contact p a b (t + 2 * H) x =
      p.value * p.boxes.mean (f x) := by
    unfold f contact FiniteLaw.prob
    rw [FiniteLaw.mul_mean, mul_left_comm]
  simp_rw [he]
  rw [← Finset.mul_sum, ← p.boxes.mean_sum Finset.univ f]
  apply mul_le_mul_of_nonneg_left _ p.nonneg
  apply p.boxes.mean_le
  intro C
  unfold f
  rw [sum_flag_mem]
  exact h.pred_mass C.cell hm hl hu

theorem Supply.compare (h : Supply A a b t H u m) (h' : Supply A b a t H u n)
    (p : Packing A L Finset.univ) (q : Packing A H₀ Finset.univ)
    (hu : u ≤ H) (hl : L ≤ H) (ht : L + u ≤ H₀) :
    q.value * m ≤ p.value * n := by
  refine le_trans ?_ (h'.contact_sum p q.feasible hl ht)
  rw [← q.total, Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (h.contact_ge p hu hl x) (q.feasible.nonneg x)

theorem Supply.size_le (h : Supply A a b t H u m) (h' : Supply A b a t H u n)
    (p : Packing A L Finset.univ) (q : Packing A H₀ Finset.univ)
    (hu : u ≤ H) (hl : L ≤ H) (ht : L + u ≤ H₀)
    {d : ℕ} (hd : n ≤ d)
    (hgap : (d : ℝ) * (p.value - q.value) < q.value) : m ≤ n := by
  by_contra! hn
  have hb : (n : ℝ) + 1 ≤ m := by exact_mod_cast (show n + 1 ≤ m from hn)
  have hd' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd)
    (sub_nonneg.mpr (p.compare q (by omega)))
  have hq := mul_le_mul_of_nonneg_left hb q.nonneg
  linarith [h.compare h' p q hu hl ht]

/-- B5.6.5. The packet sizes agree at any scale with sufficiently
small capacity drop. -/
theorem Supply.size_eq (h : Supply A a b t H u m) (h' : Supply A b a t H u n)
    (p : Packing A L Finset.univ) (q : Packing A H₀ Finset.univ)
    (hu : u ≤ H) (hl : L ≤ H) (ht : L + u ≤ H₀)
    {d : ℕ} (hm : m ≤ d) (hn : n ≤ d)
    (hgap : (d : ℝ) * (p.value - q.value) < q.value) : m = n :=
  (h.size_le h' p q hu hl ht hn hgap).antisymm (h'.size_le h p q hu hl ht hm hgap)

/-- A good root has small excess over the actual packet weight. -/
def Good (p : Packing A L Finset.univ) (a b : σ) (t m : ℕ)
    (δ : ℝ) (x : σ) : Prop :=
  contact p a b t x - m ≤ δ

/-- B5.6.6. The bound on bad mass holds for every feasible row of
the specified total mass, not just one optimal packing. -/
theorem Supply.bad_mass (h : Supply A a b t H u m) (h' : Supply A b a t H u m)
    (p : Packing A L Finset.univ) (hu : u ≤ H) (hl : L ≤ H) (ht : L + u ≤ H₀)
    (hm : Feasible A H₀ μ) (δ : ℝ) :
    δ * (∑ x, μ x * flag (¬Good p a b (t + 2 * H) m δ x)) ≤
      m * (p.value - ∑ x, μ x) := by
  have he (x : σ) :
      δ * (μ x * flag (¬Good p a b (t + 2 * H) m δ x)) ≤
        μ x * (contact p a b (t + 2 * H) x - m) := by
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hm.nonneg x)
    by_cases hx : Good p a b (t + 2 * H) m δ x
    · rw [flag_of_false (not_not.mpr hx), mul_zero]
      exact sub_nonneg.mpr (h.contact_ge p hu hl x)
    · rw [flag_of_true hx, mul_one]
      exact (lt_of_not_ge hx).le
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun x _ => he x).trans ?_
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  linarith [h'.contact_sum p hm hl ht]

end Cerny.Fan
