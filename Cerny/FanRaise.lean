module

public import Cerny.FanStar

/-!
# Case B, Part 5.2. Raising a trapped pair

The argument grows the packing value of one star at each step. It
needs no simultaneous optimizer over orientations, roots and times.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {σ α : Type*} [Fintype σ] [DecidableEq σ] {A : DFA α σ} {a b x : σ}
    {B L T t j : ℕ} {m : σ → ℝ}

def starValue (A : DFA α σ) (a b : σ) (t B : ℕ) (x : σ) : ℝ :=
  (optimum A (B - t) (star A a b t x)).value

/-- A packing moved to each root, still in the corresponding short star. -/
structure Routed (A : DFA α σ) (a b : σ) (t L : ℕ)
    (r : σ → σ → ℝ) (d : ℝ) : Prop where
  feasible : ∀ q, Feasible A L (r q)
  support : ∀ q, rowSupport (r q) ⊆ star A a b t q
  total : ∀ q, ∑ y, r q y = d

/-- B5.2.3. Short routes preserve total mass exactly. -/
theorem exists_routed (hc : A.StronglyConnected) (hn : Fintype.card σ ≤ L)
    (ht : t + L + L ≤ B) (a b x : σ) :
    ∃ r, Routed A a b (t + L) L r (starValue A a b t B x) := by
  let p := optimum A (B - t) (star A a b t x)
  choose g hg hlen using hc.short_route x
  have hq (q : σ) : (g q).length ≤ L := (hlen q).trans (by omega)
  refine ⟨fun q => A.pushRow (g q) p.row, fun q => p.feasible.push (by have := hq q; omega),
    fun q => (pushRow_support (g q) p.support).trans ?_,
    fun q => (A.pushRow_sum (g q) p.row).trans p.total⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := A.mem_act.mp hz
  have he := star_append hy (Nat.add_le_add_left (hq q) t)
  rwa [hg q] at he

def aggregate (d : ℝ) (m : σ → ℝ) (r : σ → σ → ℝ) (x : σ) : ℝ :=
  d * m x + ∑ q, m q * r q x

variable {d : ℝ} {r : σ → σ → ℝ}

omit [DecidableEq σ] in
theorem sum_aggregate (d : ℝ) (m : σ → ℝ) (r : σ → σ → ℝ) (C : Finset σ) :
    (∑ x ∈ C, aggregate d m r x) =
      d * (∑ x ∈ C, m x) + ∑ q, m q * ∑ x ∈ C, r q x := by
  unfold aggregate
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum]

omit [DecidableEq σ] in
theorem Routed.total_aggregate (h : Routed A a b t L r d) (m : σ → ℝ) :
    (∑ x, aggregate d m r x) = 2 * d * ∑ x, m x := by
  rw [sum_aggregate]
  simp only [h.total, ← Finset.sum_mul]
  ring

omit [DecidableEq σ] in
theorem Routed.cell_aggregate (h : Routed A a b t L r d)
    (hm : ∀ q, 0 ≤ m q) {C : Finset σ} (hc : Cell A L C) :
    (∑ x ∈ C, aggregate d m r x) ≤
      d * (∑ x ∈ C, m x) + ∑ q ∈ pred A a b t C, m q := by
  rw [sum_aggregate]
  apply add_le_add le_rfl
  have he (q : σ) (_ : q ∈ Finset.univ) (hn : q ∉ pred A a b t C) :
      m q * (∑ x ∈ C, r q x) = 0 := by
    suffices ∑ x ∈ C, r q x = 0 by rw [this, mul_zero]
    refine Finset.sum_eq_zero fun x hx => support_subset_iff.mp (h.support q) x ?_
    exact fun hh => hn (mem_pred.mpr ⟨x, hx, hh⟩)
  rw [← Finset.sum_subset (Finset.subset_univ (pred A a b t C)) he]
  exact Finset.sum_le_sum fun q _ =>
    mul_le_of_le_one_right (hm q) ((h.feasible q).bound C hc)

/-- B5.2.4. A bound on all reverse stars gives a feasible aggregate of
twice the original product mass. -/
theorem Routed.aggregate_feasible (h : Routed A a b t L r d)
    (hf : Far A a b B) (ht : Trapped A a b B T)
    (hd : 0 ≤ d) (hm : Feasible A (B + T) m) (hl : t + L ≤ B)
    (hrev : ∀ y, starValue A b a (t + L) B y ≤ (9 / 8) * d) :
    Feasible A L (aggregate d m r) ((9 / 8) * d) := by
  refine ⟨fun x => add_nonneg (mul_nonneg hd (hm.nonneg x))
    (Finset.sum_nonneg fun q _ => mul_nonneg (hm.nonneg q) ((h.feasible q).nonneg x)), ?_⟩
  intro C hc
  refine (h.cell_aggregate hm.nonneg hc).trans ?_
  have hlo : 0 ≤ ∑ x ∈ C, m x := Finset.sum_nonneg fun x _ => hm.nonneg x
  have hu := hm.bound C (hc.mono (by omega))
  obtain ⟨v, hv, y, hy⟩ := hc
  have hpred := ht.pred_mass hf hm hv hy (t := t) (j := B - (t + L)) (by omega)
  have hpred' := hpred.trans (mul_le_mul_of_nonneg_right (hrev y) (sub_nonneg.mpr hu))
  linarith [mul_nonneg hd hlo]

/-- B5.2.5. At a good scale the reverse orientation gains a constant
factor without division by small masses. -/
theorem star_grows (hc : A.StronglyConnected) (hf : Far A a b B)
    (ht : Trapped A a b B T) (hn : Fintype.card σ ≤ L)
    (hscale : (9 / 8) * capacity A L < 2 * capacity A (B + T))
    (hl : t + L + L ≤ B) (hd : 0 < starValue A a b t B x) :
    ∃ y, 9 / 8 * starValue A a b t B x < starValue A b a (t + L + L) B y := by
  by_contra! hrev
  let p := optimum A (B + T) Finset.univ
  let q := optimum A L Finset.univ
  obtain ⟨r, h⟩ := exists_routed hc hn hl a b x
  have hu := q.dominates (h.aggregate_feasible hf ht hd.le p.feasible hl hrev)
    (Finset.subset_univ _)
  rw [h.total_aggregate, p.total] at hu
  change (9 / 8) * q.value < 2 * p.value at hscale
  linarith [mul_lt_mul_of_pos_left hscale hd]

/-- B5.2.6. Trapping with no immediate merger forces exponential growth
of feasible star mass. -/
theorem trapped_growth (hc : A.StronglyConnected) (hf : Far A a b B)
    (ht : Trapped A a b B T) (hn : Fintype.card σ ≤ L)
    (hscale : (9 / 8) * capacity A L < 2 * capacity A (B + T))
    (hl : j * (L + L) ≤ B) :
    ∃ x, (9 / 8 : ℝ)^j ≤ starValue A a b (j * (L + L)) B x := by
  induction j generalizing a b with
  | zero =>
    have hp : A.Protected {b} B := fun _ _ _ hx _ hy _ =>
      (Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm
    refine ⟨a, ?_⟩
    rw [Nat.zero_mul, pow_zero, starValue, Nat.sub_zero]
    simpa using (optimum A B (star A a b 0 a)).lower hp
        (Finset.singleton_subset_iff.mpr (star_start _ _ _ _))
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc] at hl ⊢
    obtain ⟨x, hx⟩ := ih hf.symm ht.symm (by omega)
    obtain ⟨y, hy⟩ := star_grows hc hf.symm ht.symm hn hscale hl
      (lt_of_lt_of_le (by positivity) hx)
    exact ⟨y, (pow_succ' _ _).trans_le
      ((mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 9 / 8)).trans hy.le)⟩

/-- Either a short merger or a short route to a pair surviving through T. -/
def Raising (A : DFA α σ) (B T : ℕ) : Prop :=
  ∀ a b, ∃ v : List α, v.length ≤ B ∧
    (A.evalFrom a v = A.evalFrom b v ∨ Far A (A.evalFrom a v) (A.evalFrom b v) T)

/-- B5.2.7. The universal raising rule at a scale with bounded loss. -/
theorem raising_of_capacity (hc : A.StronglyConnected)
    (hn : Fintype.card σ ≤ L) (hl : j * (L + L) ≤ B)
    (hj : (Fintype.card σ : ℝ) < (9 / 8 : ℝ)^j)
    (hscale : (9 / 8) * capacity A L < 2 * capacity A (B + T)) :
    Raising A B T := by
  intro a b
  by_contra hn'
  have hf : Far A a b B := fun v hv he => hn' ⟨v, hv, .inl he⟩
  have ht : Trapped A a b B T := fun v hv h => hn' ⟨v, hv, .inr h⟩
  obtain ⟨x, hx⟩ := trapped_growth hc hf ht hn hscale hl
  exact hj.not_ge (hx.trans (Packing.bound _))

end Cerny.Fan
