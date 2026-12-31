module

public import Cerny.Main
public import Cerny.Effective.Vendor.C2.PulseAt

/-!
# One amplification step at one size (modified copy of MarkerGrowth, RecordsMarkReady and
RecordsMarkJump)

* `growth_at`: the body of `Cerny.Marker.growth` at one size `n`, for which the explicit
  margins `Cerny.Marker.Margins n k s a g δ β ξ τ` hold. In the original, `τ`, `k` and the
  size come from `Cerny.Marker.eventual_margins`; here they are arguments.
* `ready_at`: `Cerny.Marker.ready` at one size. The two bands come from the chart at this size;
  the `∀ᶠ` inputs are explicit size hypotheses.
* `jump_at`: `Cerny.Pulse.Base.jump` at one size; the new margin is `min μ τ`.
-/

@[expose] public section

namespace Cerny.Effective.Marker

open Cerny Cerny.Marker Cerny.Pulse Stat Finset Real

universe u v

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {q : Scale.Point ι}

/-- `Cerny.Marker.growth` at one size, with explicit margins. -/
theorem growth_at {k : ℕ} {s a g δ β ξ τ : ℝ} (hδ : 0 < δ) (hβ : 0 < β)
    (m : Margins n k s a g δ β ξ τ) {σ : Type v} (A : DFA ι (Fin n)) (Y : Finset (Fin n))
    (L R : Draw ι) (b : List ι) (P : Fin n → σ) (U : Finset (Fin n)) :
    A.LargeCongruences β → Y = A.fullImage b →
    (∀ j, ((Y.card - (A.act Y (R.word j ++ b)).card : ℕ) : ℝ) ≤ (n:ℝ)^(1-ξ)) →
    (∀ x y, x ≠ y → ∀ w : List ι, w.length ≤ n →
      (n:ℝ)^(-a) < freq A Y L x y → A.evalFrom x w ≠ A.evalFrom y w) →
    (∀ x y, ∀ w : List ι, w.length ≤ n →
      freq A Y L x y * (dist A P R b (A.evalFrom x w) (A.evalFrom y w) -
        dist A P R b x y) ≤ (n:ℝ)^(-a)) →
    (n:ℝ)^s / 8 ≤ U.card →
    (∀ x ∈ U, δ ≤ freq A Y L x x) →
    (∀ x ∈ U, ∀ y ∈ U, dist A P R b x y ≤ (n:ℝ)^(-a)) →
    ((small Y P (powerBudget n g)).card : ℝ) ≤ (n:ℝ)^(1-τ) := by
  intro hc hY hloss hi hmetric hu hf hd
  have hp := m.npos
  have hr := m.retained hδ.le hu
  obtain ⟨V,hvu,hv,hq⟩ := joint hδ.le (by positivity : 0 ≤ (n:ℝ)^(-τ))
    hf k ((zero_lt_one.trans m.big).trans_le hr)
  have hv' := hr.trans hv
  have hvn : 1 < V.card := by exact_mod_cast m.big.trans_le hv'
  have hd' := fun i (hi : i ∈ V) j (hj : j ∈ V) => hd i (hvu hi) j (hvu hj)
  obtain ⟨hprot, hdist⟩ := translates m.room (by linarith only [m.pos,m.error] : τ ≤ a)
    m.pos.le hq hd' hi hmetric
  have hball (x : Fin n) :
      (n:ℝ)^(g+2*τ) ≤ ((level (dist A P R b x) ((n:ℝ)^(-2*τ))).card : ℝ) := by
    by_cases hlarge : β*n ≤ ((level (dist A P R b x) ((n:ℝ)^(-2*τ))).card : ℝ)
    · exact (m.linear_bound hβ).trans hlarge
    have hgrowth := level_growth hc hvn hprot (dist_same A P R b x)
      (fun w hw i hi j hj => (dist_triangle A P R b x (A.evalFrom i w) (A.evalFrom j w)).trans
        (add_le_add le_rfl (hdist w hw i hi j hj))) (by positivity) (lt_of_not_ge hlarge)
      m.radius
    exact (m.ball_size hv').trans (Nat.cast_le.mpr hgrowth)
  exact m.finish (small_count hY hloss hball (by positivity))

/-- `Cerny.Marker.ready` at one size. The bands at `2+3a` and `2+4a` are inputs; `α` is a
lower bound for the density of the chart. -/
theorem ready_at {ρ p a r s β z z' t t' μ α : ℝ}
    (hn1 : 1 < n) (hB : q.Band A ρ p a (2+3*a)) (hD : q.Band A ρ p a (2+4*a))
    (ha : 0 < a) (hp : 2+9*a ≤ p) (har : a < r) (hra : r < 2*a) (hs : 0 < s)
    (hα : 0 < α) (hM : α * n ≤ A.rank q.B)
    (h₁ : 64/α ≤ (n:ℝ)^μ) (h₂ : 128/α ≤ (n:ℝ)^a) (h₃ : 3 ≤ (n:ℝ)^a)
    (h₄ : 2 ≤ (n:ℝ)^(z-(r+z'))) (h₅ : 2 ≤ (n:ℝ)^(t'-t))
    (h₆ : 6 ≤ (n:ℝ)^(t'-(r+(2+3*a)))) (h₇ : 2 ≤ (n:ℝ)^(β-s))
    (hl : 64 * (log n + 1) < (n:ℝ)^a) (hj : 64 * (log n + 1) < (n:ℝ)^(r-a)) :
    ∃ D : ℕ, Stage A q.B
      (powerBudget n (2+3*a)) (powerBudget n r) D
      (powerBudget n z') (powerBudget n t)
      (powerBudget n β) (powerBudget n z) (powerBudget n t')
      ((n:ℝ)^(1-μ)) (α/64) a s := by
  have hN : 1 ≤ (n:ℝ) := by exact_mod_cast hn1.le
  have hd := hD.upper.trans (rpow_le_rpow_of_exponent_le hN
    (show 1 + (2+4*a) - p + a ≤ 1-4*a by linarith only [hp]))
  obtain ⟨hJ,hdiam⟩ := trials hN ha hj
  have hlen := hB.toGood.duration.trans hB.fits
  refine ⟨_, hn1, hJ, by positivity, measure_room hN hα hM (ha.trans har) hra hd h₁ h₂,
    hlen, stages _ _ hN ha hl, ?_, hd, room_lists hN (ha.trans har) h₄,
    room_times hN h₅ h₆, cell_bound hN hs h₇, hdiam⟩
  intro v hv
  refine A.loss_le_activeLoss (hD.toGood.duration.trans hD.fits) ?_
  rw [List.length_append]
  have hu := room_shift (a:=a) hN h₃
  omega

/-- `Cerny.Pulse.Base.jump` at one size. `κ` is the class exponent of the automaton and
`τ`, `k` are the explicit margins of `Cerny.Marker.eventual_margins` at this size. -/
theorem jump_at {B : List ι} {β g z z' t t' a r s μ α κ τ : ℝ} {k D : ℕ}
    (h : Cerny.Effective.Pulse.BaseAt A B β z t' μ) (hα : 0 < α) (hκ : 0 < κ)
    (hc : A.LargeCongruences κ)
    (m : Margins n k s a g (α/64) κ (4*a) τ)
    (q : Stage A B (powerBudget n (2+3*a)) (powerBudget n r) D
      (powerBudget n z') (powerBudget n t)
      (powerBudget n β) (powerBudget n z) (powerBudget n t')
      ((n:ℝ)^(1-μ)) (α/64) a s) :
    Cerny.Effective.Pulse.BaseAt A B g z' t (min μ τ) := by
  obtain ⟨X,hX,hmiss,hh⟩ := h
  have hn : 1 ≤ (n:ℝ) := m.room.le
  refine ⟨X,hX,hmiss.trans (Real.rpow_le_rpow_of_exponent_le hn
    (sub_le_sub_left (min_le_left _ _) _)),?_⟩
  intro L hl hL
  obtain ⟨Q,R,hQ,hR,hnc,hmet⟩ := q.stable.pairs (pattern A X L) B
  obtain ⟨U,hU,hfreq,hdiam⟩ := sequence q.nbig q.many q.freq q.dense q.blocks hQ hR q.loss hX hL
    (fun M hm hm' => hh M (hm.trans ((Nat.mul_le_mul_left _ hl).trans q.count))
      (fun v hv => ⟨(hm' v hv).1,(hm' v hv).2.trans q.time⟩))
  rw [Pulse.sites_eq_small]
  apply le_trans _ (Real.rpow_le_rpow_of_exponent_le hn
    (sub_le_sub_left (min_le_right μ τ) 1))
  apply growth_at (by positivity) hκ m A _ Q R _ _ U hc rfl _ hnc hmet
    ((div_le_div_of_nonneg_right q.size (by norm_num)).trans hU) hfreq
    (fun x hx y hy => (hdiam x hx y hy).trans q.diameter)
  intro j
  exact (Nat.cast_le.mpr (q.loss _ ((hR j).trans (by omega)))).trans q.bound

end Cerny.Effective.Marker
