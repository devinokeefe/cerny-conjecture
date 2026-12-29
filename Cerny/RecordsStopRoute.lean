module

public import Cerny.RowanInput
public import Cerny.RecordsCalibration
public import Cerny.PhaseReturnHits
public import Cerny.ChartBad

/-!
# Stopped product. A short return law on Y

Rank loss, duration and one-point mixing are kept separate. In particular
the chart need not itself be a price minimizer.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

structure Route (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι)
    (B d : ℕ) (ρ : ℝ) : Prop where
  nonempty : Y.Nonempty
  returns : G.Returns A Y
  room : ∀ i, (G.word i).length ≤ B
  loss : ∀ i, Y.card - (A.act Y (G.word i)).card ≤ d
  mix : Mixer A G.law G.word ρ

def row (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι) : Fin n → ℝ :=
  meanCounts A Y G.law G.word

theorem row_nonneg (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι)
    (x : Fin n) : 0 ≤ row A Y G x := meanCounts_nonneg ..

theorem row_mass (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι) :
    ∑ x, row A Y G x = Y.card := sum_meanCounts ..

namespace Route

variable (g : Route A Y G B d ρ)
include g

theorem positive : 0 < (Y.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr g.nonempty)

theorem nonneg : 0 ≤ ρ := by
  obtain ⟨x, _⟩ := g.nonempty
  exact (FiniteLaw.lone_nonneg _ _).trans (g.mix x x)

theorem comparison :
    (A.wordLaw G.law G.word (FiniteLaw.uniformOn Y g.nonempty)).lone
      (FiniteLaw.uniformOn Y g.nonempty) ≤ 2 * d / (Y.card : ℝ) := by
  apply uniform_return _ _ g.nonempty g.returns
  intro i
  rw [← Nat.cast_sub (A.card_act_le _ _)]
  exact Nat.cast_le.mpr (g.loss i)

theorem close : (∑ x, |row A Y G x - setRow Y x|) ≤ 2 * (d : ℝ) := by
  have hc := meanCounts_error g.nonempty g.nonempty 1 g.comparison
  simpa only [row, Nat.cast_one, one_mul, sub_self, abs_zero, zero_add,
    mul_div_cancel₀ _ g.positive.ne'] using hc

theorem test (x : Fin n) (t : Finset (Fin n)) :
    G.law.prob (fun i => A.evalFrom x (G.word i) ∈ t) ≤
      ρ + (2 * d + (t.card : ℝ)) / Y.card := by
  let p := FiniteLaw.uniformOn Y g.nonempty
  have hm : (outputLaw A G.law G.word x).lone (A.wordLaw G.law G.word p) ≤ ρ := by
    rw [wordLaw_eq]
    exact g.mix.one_to_law x p
  have hu : p.prob (fun y => y ∈ t) ≤ (t.card : ℝ) / Y.card := by
    rw [FiniteLaw.prob, FiniteLaw.mean_uniformOn]
    have ht : ∑ y ∈ Y, flag (y ∈ t) = ((A.hits Y [] t).card : ℝ) := by
      simpa only [DFA.evalFrom_nil] using A.sum_flag_hits Y t []
    rw [ht, inv_mul_eq_div]
    apply div_le_div_of_nonneg_right _ g.positive.le
    exact Nat.cast_le.mpr (Finset.card_le_card fun _ hy =>
      by simpa using (A.mem_hits.mp hy).2)
  have he : G.law.prob (fun i => A.evalFrom x (G.word i) ∈ t) =
      (outputLaw A G.law G.word x).prob (fun y => y ∈ t) :=
    (G.law.mean_transport (fun i => A.evalFrom x (G.word i)) (fun y => flag (y ∈ t))).symm
  rw [he]
  apply (prob_compare _ p _).trans
  have hh := (FiniteLaw.lone_triangle _ (A.wordLaw G.law G.word p) p).trans
    (add_le_add hm g.comparison)
  exact (add_le_add hh hu).trans_eq (by ring)

theorem hits (V t : Finset (Fin n)) :
    G.law.mean (fun i => ((A.hits V (G.word i) t).card : ℝ)) ≤
      V.card * (ρ + (2 * d + (t.card : ℝ)) / Y.card) := by
  simp_rw [← A.sum_flag_hits]
  rw [G.law.mean_sum V (fun x i => flag (A.evalFrom x (G.word i) ∈ t))]
  apply (Finset.sum_le_sum (fun x _ => g.test x t)).trans_eq
  rw [Finset.sum_const, nsmul_eq_mul]

end Route

end Cerny.Rowan
