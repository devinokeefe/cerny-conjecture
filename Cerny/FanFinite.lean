module

public import Cerny.FanPlateau

/-!
# Case B, Part 5. Finite short-fan criterion

All horizon inequalities appear in the statement. The data at the
initial scale and the bounds for the cover are uniform in the choice
and orientation of the pair.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {R : Finset σ} {a b : σ}
    {s r k d u H B T Q D E J : ℕ} {β : ℝ}

/-- Numerical assumptions for one round of anchored compression.
The bound Q is shared by the reachability and the distance tests. -/
structure Round (n s r k d u H B T Q D E : ℕ) : Prop where
  density : 0 < r
  cutoff : 4 * r ≤ k
  interval : 0 < E
  size : r * (r * s) + r * s ≤ d
  root : n + d ^ 2 * B ≤ u
  preparation : u + d * u + 2 * n ≤ H
  protection : 3 * H + d ^ 2 * B ≤ T
  anchors : n + (d + 1) * (4 * H) + n ≤ Q
  accuracy : 4 * r * (d + 1) ^ (k + 1) ≤ D
  drop : 4 * r * (1 + 2 * d) ^ (2 * k) * d * D ≤ E
  scans : E * (u + 2 * k * u) ≤ H

theorem Round.room {n : ℕ} (h : Round n s r k d u H B T Q D E) :
    n ≤ Q ∧ H ≤ Q ∧ u ≤ H := by
  have h₁ := h.anchors
  have h₂ := h.preparation
  rw [Nat.succ_mul] at h₁
  omega

/-- B5.7.9. Starting at a distant ordered pair, the fan has cost Q. -/
theorem fan_of_far (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (h : Round (Fintype.card σ) s r k d u H B T Q D E)
    (hp : A.Protected R Q) (hra : Raising A B T)
    (hdense : Fintype.card σ ≤ R.card * r) (hf : Far A a b Q) :
    A.FanAt a b R s Q := by
  by_contra hn
  obtain ⟨h₁, h₂, h₃⟩ := h.room
  obtain ⟨x, y, t, _, ht, hx, hy⟩ :=
    exists_stable hconn (hp.mono h₁) hdense h.size h.anchors hn
  obtain ⟨m, hm, hmd, hS⟩ := hx.supply hconn hra h.root h₃ h.protection
  obtain ⟨n, _, hnd, hR⟩ := hy.supply hconn hra h.root h₃ h.protection
  obtain ⟨L, hl, hg⟩ := exists_margin (hp.mono h₂) hdense h.density h.cutoff
    h.interval h.accuracy h.drop h.scans
  exact supplies_impossible hconn hsync (hf.mono (by omega)) hS hR hm hmd hnd hl
    h.preparation hg

/-- B5.7.10. The universal ordered-pair conclusion under finite margins. -/
theorem fan_at_round (hconn : A.StronglyConnected) (hsync : A.Synchronizing)
    (hc : A.LargeCongruences β)
    (h : Round (Fintype.card σ) s r k d u H B T Q D E)
    (hp : A.Protected R J) (hra : Raising A B T)
    (hdense : Fintype.card σ ≤ R.card * r)
    (hk : (k : ℝ) < β * Fintype.card σ)
    (hl : Fintype.card σ + (k * Q + k * Q) + Q ≤ J)
    (hne : a ≠ b) : A.FanAt a b R s J := by
  have hr : 0 < R.card := Nat.pos_of_mul_pos_right (A.card_pos.trans_le hdense)
  have hk' := h.cutoff
  have hsmall : Fintype.card σ < R.card * (k + 1) :=
    hdense.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) hr)
  obtain ⟨w, hw, hf⟩ := exists_far (B := Q) hc hne hk hsmall (hp.mono (by omega))
  obtain ⟨z, v, hv, he, hmem, hi⟩ :=
    fan_of_far hconn hsync h (hp.mono (by omega)) hra hdense hf
  refine ⟨z, fun i => w ++ v i, fun i => ?_, fun i => ?_, fun i => ?_, ?_⟩
  · rw [List.length_append]
    have := hv i
    omega
  · rw [DFA.evalFrom_of_append, he]
  · rw [DFA.evalFrom_of_append]
    exact hmem i
  · simpa only [DFA.evalFrom_of_append] using hi

end Cerny.Fan
