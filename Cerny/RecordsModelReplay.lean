module

public import Cerny.RecordsModelInput
public import Cerny.PhaseReturnRepeat

/-!
# The cheap chart. Uniform loss before the quadratic threshold

A word with large loss can be replayed on an arbitrary almost-full
part of the chart. The mixer is sampled only to choose a new prefix.
The final rank comparison is deterministic.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

variable {G : Draw ι} {ρ : ℝ}

theorem advance (g : Route A Y G B d ρ)
    (hZ : 10*(Y\Z).card ≤ Y.card)
    (h : 10*(Y.card*ρ + 3*d) ≤ (↑(Y.card-(A.act Y w).card):ℝ)) :
    ∃ i, Y.card - (A.act Y w).card ≤
      2*(Z.card - (A.act Z (G.word i ++ w)).card) := by
  obtain ⟨T,hT,hs,ht⟩ := A.exists_collision_subset Y w
  obtain ⟨i,hi⟩ := G.law.exists_le_mean (fun i => ((A.hits (Y\Z) (G.word i) T).card:ℝ))
  let l := Y.card - (A.act Y w).card
  have hp := card_sdiff_add_card_eq_card hT
  have h₀ := g.positive
  have h₁ := g.nonneg
  have h₂ : (T.card:ℝ) ≤ 2*l := by
    exact_mod_cast (show T.card ≤ 2*l by unfold l; omega)
  have hz : 10*((Y\Z).card:ℝ) ≤ Y.card := by exact_mod_cast hZ
  have h₃ := hi.trans (g.hits (Y\Z) T)
  have hsmall : 30*d ≤ l := by
    have hh : 30*(d:ℝ) ≤ l := by linarith only [h, mul_nonneg h₀.le h₁]
    exact_mod_cast hh
  have hc : 4 * (A.hits (Y\Z) (G.word i) T).card ≤ l := by
    have h₄ : 10*((A.hits (Y\Z) (G.word i) T).card:ℝ) ≤
        Y.card*ρ + (2*d + (T.card:ℝ)) := by
      apply le_trans (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 10))
      rw [← mul_assoc]
      apply (mul_le_mul_of_nonneg_right hz (by positivity)).trans
      rw [mul_add,mul_div_cancel₀ _ h₀.ne']
    have hh : 4*((A.hits (Y\Z) (G.word i) T).card:ℝ) ≤ l := by
      change 10*((Y.card:ℝ)*ρ + 3*d) ≤ (l:ℝ) at h
      linarith only [h₂,h₄,h, (Nat.cast_nonneg d : (0:ℝ) ≤ d),
        (Nat.cast_nonneg l : (0:ℝ) ≤ l)]
    exact_mod_cast hh
  have hhit := A.card_hits_subset Y Z T (G.word i)
  have hcover := A.hits_return_lower Y T (G.word i) hT (g.returns i)
  have hcost := A.card_hits_add_card_act_le Z T (G.word i) w
  have hl := g.loss i
  exact ⟨i, by unfold l at *; omega⟩

theorem loss_by_replay (g : Route A (A.fullImage a) G B d ρ)
    (k : ℕ) (hsize : 10*(A.rank a - A.minRank H + 1) ≤ A.rank a)
    (hfit : a.length + k*(B + w.length + a.length) ≤ H)
    (hbound : 10*(A.rank a*ρ + 3*d) ≤ E) (hk : 2*(n:ℝ) ≤ k*E) :
    (↑(A.rank a - (A.act (A.fullImage a) w).card):ℝ) ≤ E := by
  by_contra! hb
  let Y := A.fullImage a
  let l := Y.card - (A.act Y w).card
  let u := Y.card - A.minRank H + 1
  let C := B + w.length + a.length
  have hstep (Z : Finset (Fin n)) (hz : Z ⊆ Y) (hZ : 10*(Y\Z).card ≤ Y.card) :
      ∃ v : List ι, v.length ≤ C ∧ A.act Z v ⊆ Y ∧
        l ≤ 2*(Z.card - (A.act Z v).card) ∧ Z.card - (A.act Z v).card ≤ Y.card := by
    obtain ⟨i,hi⟩ := advance g hZ (hbound.trans hb.le)
    refine ⟨G.word i ++ w ++ a, ?_, ?_, ?_, (Nat.sub_le _ _).trans (card_le_card hz)⟩
    · simp only [C,List.length_append]
      have := g.room i
      omega
    · rw [DFA.act_append]
      exact A.act_subset_fullImage _ _
    · rw [DFA.act_append]
      exact hi.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (A.card_act_le _ a) _))
  have hu : 10*u ≤ Y.card := hsize
  have hku : 2*u ≤ 2*(Y.card-Y.card)+k*l := by
    have hh : 2*n ≤ k*l := by
      have : 2*(n:ℝ) ≤ (k:ℝ)*l := hk.trans (mul_le_mul_of_nonneg_left hb.le (Nat.cast_nonneg k))
      exact_mod_cast this
    have : Y.card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin n)
    omega
  obtain ⟨v,hv,_,hl,_⟩ := A.repeat_advances hu hstep k Y (Subset.refl _) (by omega) hku
  have hlen : (a++v).length ≤ H := by
    rw [List.length_append]
    unfold C at hv
    omega
  have he := A.minRank_le hlen
  rw [DFA.rank,DFA.fullImage_append] at he
  change A.minRank H ≤ (A.act Y v).card at he
  unfold u at hl
  omega

end Cerny.Model

