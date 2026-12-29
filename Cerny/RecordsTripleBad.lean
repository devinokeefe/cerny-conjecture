module

public import Cerny.RecordsTripleRead

/-! # Ratio three. Fresh arrivals and the exceptional set for the common tree. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}


open Chart
variable {D₀ : ℕ} {τ c : ℝ}

theorem arrival (g : Route A Y G B D₀ τ)
    (hr : 0 < r) (hc : c * (Y.card:ℝ) = r)
    (hS : (∑ x ∈ X, (c • row A Y G) x) ≤ 2) (y : Fin n) :
    G.law.prob (fun i => A.evalFrom y (G.word i) ∈ X) ≤ τ + 2/r := by
  let p := FiniteLaw.uniformOn Y g.nonempty
  let q := A.wordLaw G.law G.word p
  have hmix : (outputLaw A G.law G.word y).lone q ≤ τ := by
    rw [show q = p.mixture (outputLaw A G.law G.word) by exact wordLaw_eq ..]
    exact g.mix.one_to_law y p
  have h : r * q.prob (fun x => x ∈ X) ≤ 2 := by
    have hw (x) : (c • row A Y G) x = r * q.wt x := by
      rw [Pi.smul_apply,smul_eq_mul,row,meanCounts_eq A g.nonempty,← mul_assoc,hc]
    have hu : q.prob (fun x => x ∈ X) = ∑ x ∈ X, q.wt x := by
      rw [FiniteLaw.prob,FiniteLaw.mean]
      simp [flag,mul_ite]
    rw [hu,Finset.mul_sum]
    simpa only [hw] using hS
  have hu : G.law.prob (fun i => A.evalFrom y (G.word i) ∈ X) =
      (outputLaw A G.law G.word y).prob (fun x => x ∈ X) :=
    (G.law.mean_transport (fun i => A.evalFrom y (G.word i)) (fun x => flag (x ∈ X))).symm
  rw [hu]
  exact (prob_compare _ q _).trans (add_le_add hmix ((le_div_iff₀' hr).mpr h))

def multiple (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι) (x : Fin n) : ℝ :=
  G.law.prob fun i => (cell A Y (G.word i) x).card ≠ 1

theorem multiple_cost (g : Route A Y G B D₀ τ) : ∑ x ∈ Y, multiple A Y G x ≤ 2 * (D₀:ℝ) := by
  unfold multiple FiniteLaw.prob
  rw [← G.law.mean_sum Y (fun x i => flag ((cell A Y (G.word i) x).card ≠ 1))]
  apply G.law.mean_le
  intro i
  have hx (x) (h : x ∈ Y) : flag ((cell A Y (G.word i) x).card ≠ 1) ≤
      |(counts A Y (G.word i) - setRow Y) x| := by
    rw [Pi.sub_apply,Weight.counts_cell,setRow,ite_eq_left h]
    generalize (cell A Y (G.word i) x).card = l
    by_cases hl : l ≠ 1
    · rw [flag_of_true hl]
      rcases l with _|l
      · norm_num
      have h' : 2 ≤ (l.succ:ℝ) := by exact_mod_cast (by omega : 2 ≤ l.succ)
      exact le_trans (by linarith only [h']) (le_abs_self _)
    rw [flag_of_false hl]
    exact abs_nonneg _
  have hd : (Y.card:ℝ) - (A.act Y (G.word i)).card ≤ D₀ := by
    rw [← Nat.cast_sub (A.card_act_le ..)]
    exact Nat.cast_le.mpr (g.loss i)
  exact (Finset.sum_le_sum hx).trans ((Finset.sum_le_univ_sum_of_nonneg
    (fun x => abs_nonneg _)).trans ((Scale.count_error (g.returns i)).le.trans
      (by linarith only [hd])))

theorem exceptional (g : Route A Y G B D₀ τ)
    (he' : e ≤ 1) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hne : |c - 1/3| ≤ 1/300) :
    ∃ U ⊆ Y, (U.card:ℝ)*e ≤ 402*D₀ ∧
      (∀ x ∈ Y, x ∉ U → |(c • row A Y G) x - 1/3| < 1/100) ∧
      (∀ x ∈ Y, x ∉ U → multiple A Y G x ≤ e) := by
  let f := fun x => 200 * |row A Y G x - setRow Y x| + multiple A Y G x
  let U := Y.filter (fun x => e < f x)
  have hh (x : Fin n) : 0 ≤ multiple A Y G x := G.law.prob_nonneg _
  have hu : U ⊆ Y := Finset.filter_subset _ _
  have hx (x : Fin n) (hx : x ∈ Y) (hn : x ∉ U) : f x ≤ e :=
    le_of_not_gt (fun h => hn (Finset.mem_filter.mpr ⟨hx,h⟩))
  refine ⟨U,hu,?_,?_,?_⟩
  · have h (x) (h : x ∈ U) : e ≤ f x := (Finset.mem_filter.mp h).2.le
    have hb := (Finset.sum_le_sum h).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hu (fun x _ _ =>
        add_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (hh x)))
    have hr : (∑ x ∈ Y, |row A Y G x - setRow Y x|) ≤ 2*(D₀:ℝ) :=
      (Finset.sum_le_univ_sum_of_nonneg (fun x => abs_nonneg _)).trans g.close
    dsimp [f] at hb
    rw [Finset.sum_const,nsmul_eq_mul,Finset.sum_add_distrib, ← Finset.mul_sum] at hb
    linarith only [hb,hr,multiple_cost g]
  · intro x hx' hn
    have h := (hx x hx' hn).trans he'
    dsimp [f] at h
    rw [setRow,ite_eq_left hx'] at h
    have hm := mul_le_mul_of_nonneg_right hc' (abs_nonneg (row A Y G x - 1))
    rw [Pi.smul_apply,smul_eq_mul]
    apply (abs_sub_le _ c _).trans_lt
    rw [show c*row A Y G x-c = c*(row A Y G x-1) by ring, abs_mul,abs_of_nonneg hc]
    linarith only [hm,hne,h,hh x]
  · intro x hy hn
    exact le_trans (le_add_of_nonneg_left (by positivity)) (hx x hy hn)

end Cerny.Triple

