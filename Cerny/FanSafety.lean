module

public import Cerny.FanTransport

/-!
# Case B, Part 5.6. Packet transport and safe labels

For a prescribed target event choose the packets at all roots before
transporting the mass. A successful step is detected with conditional
probability at least the reciprocal packet size. The induction allows
either orientation and a fresh choice of packets at each step.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ}
    {a b x : σ} {t H u m L H₀ j : ℕ} {μ : σ → ℝ} {δ r : ℝ}

/-- The mass at a state is divided among the targets in its packet. -/
def transport (m : ℕ) (μ : σ → ℝ) (f : σ → Finset σ) (y : σ) : ℝ :=
  (∑ x, μ x * setRow (f x) y) / m

theorem transport_pairing (m : ℕ) (μ : σ → ℝ) (f : σ → Finset σ) (g : σ → ℝ) :
    (∑ y, transport m μ f y * g y) = (∑ x, μ x * ∑ y ∈ f x, g y) / m := by
  unfold transport
  simp only [div_mul_eq_mul_div, Finset.sum_mul]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, sum_setRow_mul]

theorem transport_total {f : σ → Finset σ} (μ : σ → ℝ)
    (hm : 0 < m) (hf : ∀ x, (f x).card = m) :
    (∑ y, transport m μ f y) = ∑ x, μ x := by
  have he := transport_pairing m μ f (fun _ => 1)
  simpa only [mul_one, Finset.sum_const, nsmul_eq_mul, hf, ← Finset.sum_mul,
    mul_div_cancel_right₀ _ ((Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0))] using he

/-- B5.6.7. Transport loses u units of horizon and preserves feasibility. -/
theorem Supply.transport_feasible (h : Supply A b a t H u m)
    {f : σ → Finset σ}
    (hf : ∀ x, Packet A a b (t + 2 * H) H m x (f x))
    (hm : 0 < m) (hl : L ≤ H) (ht : L + u ≤ H₀) (hr : Feasible A H₀ μ) :
    Feasible A L (transport m μ f) := by
  refine ⟨fun y => div_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hr.nonneg x) ((setRow_unit _).nonneg y)) (Nat.cast_nonneg _), ?_⟩
  intro C hc
  rw [← sum_flag_mem, transport_pairing, div_le_iff₀ (Nat.cast_pos.mpr hm), one_mul]
  refine le_trans ?_ (h.pred_mass hc hr hl ht)
  rw [← sum_flag_mem (pred A a b (t + 2 * H) C) μ]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hr.nonneg x)
  have he : (fun y => flag (y ∈ C)) = setRow C := by
    funext y
    by_cases hy : y ∈ C <;> simp [hy, setRow]
  change (∑ y ∈ f x, (fun y => flag (y ∈ C)) y) ≤ _
  rw [he, hit_sum_swap (hf x).safe (hc.mono hl)]
  apply flag_mono
  rintro ⟨y, hy, hy'⟩
  exact mem_pred.mpr ⟨y, hy, (hf x).targets hy'⟩

/-- A root can reach the event along a single admissible packet edge. -/
def toEvent (A : DFA α σ) (a b : σ) (t H m : ℕ) (E : σ → Prop) (x : σ) : Prop :=
  ∃ y, Step A a b t H m x y ∧ E y

/-- Mass of an arbitrary event under a non-normalized state row. -/
def weight (μ : σ → ℝ) (E : σ → Prop) : ℝ := ∑ x, μ x * flag (E x)

/-- B5.6.8. Select a success packet when the target is reachable. -/
theorem Supply.transport_event (h : Supply A a b t H u m)
    (h' : Supply A b a t H u m)
    (hm : 0 < m) (hu : u ≤ H) (hl : L ≤ H) (ht : L + u ≤ H₀)
    (hr : Feasible A H₀ μ) (E : σ → Prop) :
    ∃ ν : σ → ℝ, Feasible A L ν ∧ (∑ x, ν x) = (∑ x, μ x) ∧
      weight μ (toEvent A a b (t + 2 * H) H m E) ≤ m * weight ν E := by
  have pick (x : σ) : ∃ S, Packet A a b (t + 2 * H) H m x S ∧
      flag (toEvent A a b (t + 2 * H) H m E x) ≤ ∑ y ∈ S, flag (E y) := by
    by_cases hx : toEvent A a b (t + 2 * H) H m E x
    · rw [flag_of_true hx]
      obtain ⟨y, ⟨S, hs, hy⟩, he⟩ := hx
      refine ⟨S, hs, ?_⟩
      have h₁ := Finset.single_le_sum (s := S) (f := fun z => flag (E z))
        (fun _ _ => flag_nonneg _) hy
      rwa [flag_of_true he] at h₁
    · obtain ⟨S, hs⟩ := h.packet_at hu x
      rw [flag_of_false hx]
      exact ⟨S, hs, Finset.sum_nonneg fun _ _ => flag_nonneg _⟩
  choose f hf hsel using pick
  refine ⟨transport m μ f, h'.transport_feasible hf hm hl ht hr,
    transport_total μ hm (fun x => (hf x).size), ?_⟩
  unfold weight
  rw [transport_pairing, mul_div_cancel₀ _ ((Nat.cast_ne_zero.mpr hm.ne' : (m : ℝ) ≠ 0))]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hsel x) (hr.nonneg x)

omit [DecidableEq σ] in
theorem unsafe_weight {G : σ → Prop} (hm : ∀ x, 0 ≤ μ x) :
    let E := fun y => ¬Safe A a b t H m G j y
    weight μ (fun x => ¬Safe A a b t H m G (j+1) x) ≤
      weight μ (fun x => ¬G x) + weight μ (toEvent A a b t H m E) +
        weight μ (toEvent A b a t H m E) := by
  intro E
  unfold weight
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hm x)
  by_cases hx : ¬G x
  · rw [flag_of_true hx]
    exact (flag_le_one _).trans ((le_add_of_nonneg_right (flag_nonneg _)).trans
      (le_add_of_nonneg_right (flag_nonneg _)))
  by_cases hf : toEvent A a b t H m E x
  · rw [flag_of_true hf]
    exact (flag_le_one _).trans ((le_add_of_nonneg_left (flag_nonneg _)).trans
      (le_add_of_nonneg_right (flag_nonneg _)))
  by_cases hr : toEvent A b a t H m E x
  · rw [flag_of_true hr]
    exact (flag_le_one _).trans (le_add_of_nonneg_left
      (add_nonneg (flag_nonneg _) (flag_nonneg _)))
  have hh : Safe A a b t H m G (j+1) x := by
    rw [Safe]
    refine ⟨not_not.mp hx, ?_⟩
    intro y hy
    by_contra hn
    rcases hy with h | h
    · exact hf ⟨y, h, hn⟩
    · exact hr ⟨y, h, hn⟩
  rw [flag_of_false (not_not.mpr hh)]
  exact add_nonneg (add_nonneg (flag_nonneg _) (flag_nonneg _)) (flag_nonneg _)

/-- B5.6.9. The cost factor for a direction choice is at most 1+2m. -/
theorem safety_arithmetic {A₀ B C α β X P z : ℝ}
    (hz : 0 ≤ z) (ha : 0 ≤ α) (hb : 1 ≤ β)
    (ht : X ≤ A₀ + B + C)
    (h₀ : z * A₀ ≤ α) (h₁ : z * B ≤ P * (β * α))
    (h₂ : z * C ≤ P * (β * α)) :
    z * X ≤ ((1 + 2 * P) * β) * α := by
  linarith [mul_le_mul_of_nonneg_left ht hz, mul_le_mul_of_nonneg_right hb ha]

/-- B5.6.10. The mass of roots that can reach a bad one in j steps
is small. The direction may depend on the initial root. -/
theorem Supply.unsafe_mass (h : Supply A a b t H u m) (h' : Supply A b a t H u m)
    (p : Packing A L Finset.univ) (hm : 0 < m) (hu : u ≤ H)
    (hL : L + u + j * u ≤ H) (hd : 0 ≤ δ)
    (hr : Feasible A (L + u + j * u) μ) (hgap : (∑ x, μ x) ≤ p.value) :
    δ * weight μ (fun x =>
      ¬Safe A a b (t + 2 * H) H m (Good p a b (t + 2 * H) m δ) j x) ≤
      (1 + 2 * (m : ℝ))^j * (m * (p.value - ∑ x, μ x)) := by
  induction j generalizing μ with
  | zero =>
    rw [pow_zero, one_mul]
    exact h.bad_mass h' p hu (by omega) (by omega) hr δ
  | succ j ih =>
    rw [Nat.succ_mul] at hr hL
    let G := Good p a b (t + 2 * H) m δ
    let E := fun y => ¬Safe A a b (t + 2 * H) H m G j y
    have hL' : L + u + j * u ≤ H := by omega
    have hl' : L + u + j * u + u ≤ L + u + (j * u + u) := by omega
    obtain ⟨μ₁, hr₁, he₁, hh₁⟩ := h.transport_event h' hm hu hL' hl' hr E
    obtain ⟨μ₂, hr₂, he₂, hh₂⟩ := h'.transport_event h hm hu hL' hl' hr E
    have hu₁ := ih hL' hr₁ (he₁.trans_le hgap)
    have hu₂ := ih hL' hr₂ (he₂.trans_le hgap)
    rw [he₁] at hu₁
    rw [he₂] at hu₂
    rw [pow_succ']
    have hb : (1 : ℝ) ≤ (1 + 2 * (m : ℝ)) ^ j :=
      one_le_pow₀ (le_add_of_nonneg_right (by positivity))
    refine safety_arithmetic hd
      (mul_nonneg (Nat.cast_nonneg m) (sub_nonneg.mpr hgap)) hb
      (unsafe_weight hr.nonneg)
      (h.bad_mass h' p hu (by omega) (by omega) hr δ) ?_ ?_
    · refine (mul_le_mul_of_nonneg_left hh₁ hd).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu₁ (Nat.cast_nonneg _)
    · refine (mul_le_mul_of_nonneg_left hh₂ hd).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu₂ (Nat.cast_nonneg _)

end Cerny.Fan
