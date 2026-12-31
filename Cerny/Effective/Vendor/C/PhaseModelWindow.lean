module

public import Cerny.PhaseModelInsertion

/-!
# Physical time window for a two-sided insertion at a fixed pre-two price

Modified copy of `Cerny/PhaseModelWindow.lean`: `Model.window` becomes `window_at`, with the
hypotheses `1 ≤ n` and `256 ≤ n^ζ` in place of `∀ᶠ n in atTop`. The private helpers are
unchanged.
-/

@[expose] public section
noncomputable section

namespace Cerny.Effective.Model

open Cerny Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}


open Real Filter

variable {ζ : ℝ} {b J : List ι}

private lemma count_order (h : H ≤ n^2) :
    count A (A.fullImage b) (b++J) H ≤ (A.orderedReturns b (n^2)).card := by
  let f := fun (g : ↥(A.fullImage b) → Fin n) x => A.evalFrom (g x) J
  unfold count
  refine (card_le_card (t:=(A.orderedReturns b (n^2)).image f) ?_).trans card_image_le
  intro x hx
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := A.mem_shortMaps.mp hg
  refine mem_image.mpr ⟨_,(A.mem_orderedReturns b).mpr ⟨v,hv.trans h,rfl⟩,?_⟩
  funext y
  simp only [f,DFA.evalFrom_of_append]

private lemma window_gap (hn : 1 ≤ (n:ℝ)) (hz : 0 < ζ) (hu : 100*ζ ≤ 1)
    (hp : 256 ≤ (n:ℝ)^ζ) :
    64*(n:ℝ)^(1-20*ζ) <
      (1/((n:ℝ)^(ζ/10))^20)^2 * (powerBudget n (1-7*ζ):ℝ) := by
  have hn' := zero_lt_one.trans_le hn
  have h1 : 2 ≤ (n:ℝ)^(1-7*ζ) :=
    (show (2:ℝ) ≤ 256 by norm_num).trans (hp.trans
      (rpow_le_rpow_of_exponent_le hn (by linarith only [hz,hu])))
  have h2 : (n:ℝ)^(1-7*ζ) ≤ 2 * powerBudget n (1-7*ζ) := by
    unfold powerBudget
    linarith only [h1,Nat.lt_floor_add_one ((n:ℝ)^(1-7*ζ))]
  have he : (((n:ℝ)^(ζ/10))^20)^2 = (n:ℝ)^(4*ζ) := by
    rw [← rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ)),
      ← rpow_mul_natCast (by positivity : 0 ≤ (n:ℝ))]
    congr 1
    push_cast
    ring
  rw [div_pow,one_pow,he,div_mul_eq_mul_div,one_mul,lt_div_iff₀ (by positivity),
    mul_assoc,← rpow_add hn',show 1-20*ζ+4*ζ=1-16*ζ by ring]
  have hk : 256*(n:ℝ)^(1-16*ζ) ≤ (n:ℝ)^(1-7*ζ) := by
    refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ (n:ℝ)^(1-16*ζ))).trans ?_
    rw [← rpow_add hn']
    exact rpow_le_rpow_of_exponent_le hn (by linarith only [hz])
  linarith only [hk,h2,show 0 < (n:ℝ)^(1-16*ζ) by positivity]

private lemma window_len (hn : 1 ≤ (n:ℝ)) (hz : 0 < ζ)
    (hp : 256 ≤ (n:ℝ)^ζ) :
    2*n*powerBudget n (1-7*ζ) + powerBudget n (2-10*ζ) ≤ powerBudget n (2-6*ζ) ∧
    powerBudget n (2-6*ζ) ≤ n^2 := by
  have hn' := zero_lt_one.trans_le hn
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    refine (add_le_add (mul_le_mul_of_nonneg_left (powerBudget_le _) (by positivity))
      (powerBudget_le _)).trans ?_
    have hb : (n:ℝ) * (n:ℝ)^(1-7*ζ) = (n:ℝ)^(2-7*ζ) := by
      rw [show 2-7*ζ = 1+(1-7*ζ) by ring, rpow_add hn', rpow_one]
    have hc : (n:ℝ)^(2-10*ζ) ≤ (n:ℝ)^(2-7*ζ) :=
      rpow_le_rpow_of_exponent_le hn (by linarith only [hz])
    rw [mul_assoc,hb]
    refine (show _ ≤ 3*(n:ℝ)^(2-7*ζ) by linarith only [hc]).trans ?_
    refine (mul_le_mul_of_nonneg_right ((show (3:ℝ) ≤ 256 by norm_num).trans hp)
      (by positivity : 0 ≤ (n:ℝ)^(2-7*ζ))).trans_eq ?_
    rw [← rpow_add hn',show ζ+(2-7*ζ)=2-6*ζ by ring]
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [Nat.cast_pow,← rpow_two]
    exact (powerBudget_le _).trans (rpow_le_rpow_of_exponent_le hn (by linarith only [hz]))

theorem window_at (hi : HasInsertion.{u}) {ζ : ℝ} (hz : 0 < ζ) (hu : 100*ζ ≤ 1)
    {n : ℕ} (hn : 1 ≤ (n:ℝ)) (hp : 256 ≤ (n:ℝ)^ζ) :
    ∀ {ι : Type u} {A : DFA ι (Fin n)} {b J : List ι},
    (b++J).length ≤ powerBudget n (2-10*ζ) →
    Real.log ((A.orderedReturns b (n^2)).card:ℝ) ≤ (n:ℝ)^(1-20*ζ) →
    ∃ L R : Draw ι, (∀ i j, (L.word i).length + 2*n + (R.word j).length +
      (b++J).length ≤ powerBudget n (2-6*ζ)) ∧
      Insertion A (A.fullImage b) (b++J) L R (1/((n:ℝ)^(ζ/10))^20) := by
  intro ι A b J ht hlog
  have hn' := zero_lt_one.trans_le hn
  obtain ⟨hl,hh⟩ := window_len hn hz hp
  let s := powerBudget n (1-7*ζ)
  have hs : 2*n*s ≤ n^2 := (Nat.le_add_right _ _).trans (hl.trans hh)
  have hc : 0 < (count A (A.fullImage b) (b++J) (2*n*s):ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ((A.shortMaps_nonempty _).image _))
  have hcount := (Real.log_le_log hc (Nat.cast_le.mpr (count_order hs))).trans hlog
  obtain ⟨L,R,hL,hI⟩ := hi n ι A (A.fullImage b) (b++J) s
    (ε:=1/((n:ℝ)^(ζ/10))^20) (by positivity)
    ((mul_le_mul_of_nonneg_left hcount (by norm_num : (0:ℝ) ≤ 64)).trans_lt
      (window_gap hn hz hu hp))
  exact ⟨L,R,fun i j => (Nat.add_le_add (hL i j) ht).trans hl,hI⟩

end Cerny.Effective.Model
