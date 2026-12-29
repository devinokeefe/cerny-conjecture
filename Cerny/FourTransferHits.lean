module

public import Cerny.FourTransferInput

/-! # Coupling (69). Coverage of arbitrary prescribed origins -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

open Chart

theorem point_lower (g : Route A Y G B d ρ) (x : Fin n) (hs : X ⊆ Y) :
    (X.card:ℝ)/Y.card ≤
      G.law.prob (fun i => A.evalFrom x (G.word i) ∈ X) +
      (ρ + 2*d/(Y.card:ℝ)) := by
  let p := FiniteLaw.uniformOn Y g.nonempty
  let q := outputLaw A G.law G.word x
  have hm : q.lone (A.wordLaw G.law G.word p) ≤ ρ := by
    rw [wordLaw_eq]
    exact g.mix.one_to_law x p
  have hh := (FiniteLaw.lone_triangle _ (A.wordLaw G.law G.word p) p).trans
    (add_le_add hm g.comparison)
  have he : G.law.prob (fun i => A.evalFrom x (G.word i) ∈ X) =
      q.prob (fun y => y ∈ X) :=
    (G.law.mean_transport (fun i => A.evalFrom x (G.word i)) (fun y => flag (y ∈ X))).symm
  have hu : p.prob (fun y => y ∈ X) = (X.card:ℝ)/Y.card := by
    rw [FiniteLaw.prob,FiniteLaw.mean_uniformOn]
    have ht : ∑ y ∈ Y, flag (y ∈ X) = ((A.hits Y [] X).card : ℝ) := by
      simpa only [DFA.evalFrom_nil] using A.sum_flag_hits Y X []
    have hH : A.hits Y [] X = X := by
      ext y
      simp only [DFA.mem_hits,DFA.evalFrom_nil]
      exact ⟨And.right,fun hy => ⟨hs hy,hy⟩⟩
    rw [ht,hH,inv_mul_eq_div]
  rw [he,← hu]
  have hc := prob_compare p q (fun y => y ∈ X)
  rw [FiniteLaw.lone_comm] at hc
  linarith only [hh,hc]

theorem coverage (g : Route A Y G B d ρ) (hs : X ⊆ Y)
    (hu : α*n ≤ U.card)
    (hh : ∀ i, ((A.hits U (G.word i) X).card:ℝ) ≤ D+F) :
    α*X.card ≤ transferFee n d ρ D + F := by
  have hp : (U.card:ℝ)*((X.card:ℝ)/Y.card) ≤
      (D+F) + U.card*(ρ+2*d/(Y.card:ℝ)) := by
    have hl := sum_le_sum (s:=U) (fun x _ => point_lower g x hs)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at hl
    refine hl.trans (add_le_add ?_ le_rfl)
    simp_rw [FiniteLaw.prob]
    rw [← G.law.mean_sum U (fun x i => flag (A.evalFrom x (G.word i) ∈ X))]
    exact G.law.mean_le fun i => (A.sum_flag_hits U X (G.word i)).trans_le (hh i)
  have hy := g.positive
  have hn : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ Y).trans_eq (Fintype.card_fin _))
  have hn' : (U.card:ℝ) ≤ n := Nat.cast_le.mpr ((card_le_univ U).trans_eq (Fintype.card_fin _))
  have ha : 0 ≤ D+F := by
    obtain ⟨i⟩ := G.law.exists_sample
    exact (Nat.cast_nonneg _).trans (hh i)
  have ht : 0 ≤ D+F+U.card*ρ := add_nonneg ha
    (mul_nonneg (Nat.cast_nonneg _) g.nonneg)
  have hu' := mul_le_mul_of_nonneg_right hn' g.nonneg
  have hz := mul_le_mul_of_nonneg_left hn ht
  have hn₀ := hy.trans_le hn
  field_simp at hp
  apply le_of_mul_le_mul_right _ hn₀
  unfold transferFee
  linarith only [hp,hz,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) X.card),
    mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_right hu' hn₀.le]

theorem hit_charge
    (hloss : ((U.card - (A.act U (v++w)).card:ℕ):ℝ) ≤ D)
    (hc : ((A.act X w).card:ℝ) ≤ F) :
    ((A.hits U v X).card:ℝ) ≤ D+F := by
  have ht := A.card_hits_add_card_act_le U X v w
  have he : (A.hits U v X).card ≤ (U.card - (A.act U (v++w)).card) + (A.act X w).card :=
    by omega
  exact (Nat.cast_le.mpr he).trans (by rw [Nat.cast_add]; exact add_le_add hloss hc)

end Cerny.Four
