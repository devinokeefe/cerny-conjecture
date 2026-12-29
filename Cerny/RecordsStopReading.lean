module

public import Cerny.RecordsStopProduct
public import Cerny.RecordsStopProbe

/-!
# Subquadratic mixing. Approximation after a common terminal product
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {ε : ℝ}

theorem Balance.probes (h : Balance A b C k U P) (hu : Through U H) (hp : Through P H)
    (hk : 0 < k) (hC : k ≤ n*C)
    (hsize : (n:ℝ)^2 * Real.exp (-ε*N) < 1) :
    ∃ V : Fin N → List ι, (∀ i, (V i).length ≤ H) ∧
      ∀ x y, (∀ j, A.evalFrom x (V j ++ b) = A.evalFrom y (V j ++ b)) →
        U.mean (apart A x y) ≤ 16*n*C*ε/k + P.mean (heavy A b C x) := by
  let W := join 1 U P
  let E (p : Fin n × Fin n) (i : W.Ω) :=
    A.evalFrom p.1 (W.word i ++ b) ≠ A.evalFrom p.2 (W.word i ++ b)
  have hcard : (Fintype.card (Fin n × Fin n):ℝ) * Real.exp (-ε*N) < 1 := by
    simpa only [sq,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using hsize
  obtain ⟨s,hs⟩ := Probe.menu W.law E hcard
  refine ⟨fun j => W.word (s j),fun j => (hu.join hp 1) _,?_⟩
  intro x y hsame
  have he : W.mean (seen A b x y) ≤ ε :=
    hs (x,y) (fun j => not_not.mpr (hsame j))
  have hw : U.mean (seen A b x y) + P.mean (seen A b x y) ≤ 2*ε := by
    have h' := mean_join 1 U P (seen A b x y)
    rw [Nat.cast_one,one_mul,show (1:ℝ)+1=2 by norm_num] at h'
    exact h'.symm.trans_le (mul_le_mul_of_nonneg_left he (by norm_num))
  have hkp : (k:ℝ) ≤ 8*n*C := by
    have hx : (k:ℝ) ≤ n*(C:ℝ) := by exact_mod_cast hC
    linarith only [hx,Nat.cast_nonneg (α := ℝ) k]
  have hxp : 0 ≤ P.mean (seen A b x y) := P.law.mean_nonneg (fun _ => flag_nonneg _)
  have h' := h x y
  change _ ≤ _ + k * P.mean (fun v => seen A b x y v + heavy A b C x v) at h'
  rw [Draw.mean_add] at h'
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity : (0:ℝ)<k)]
  linarith only [h',mul_le_mul_of_nonneg_right hkp hxp,
    mul_le_mul_of_nonneg_left hw (by positivity : (0:ℝ)≤8*n*C)]

theorem heavy_sum {D : ℝ} (f : List ι) (hC : 0 < C)
    (hl : ∀ i, (↑(Y.card - (A.act Y ((f ++ P.word i) ++ b)).card):ℝ) ≤ D) :
    (∑ x ∈ Y, P.mean (heavy A b C (A.evalFrom x f))) ≤ n/(C:ℝ) + D := by
  let T := Rowan.largeTargets A b C
  unfold Draw.mean
  rw [← FiniteLaw.mean_sum]
  apply P.law.mean_le
  intro i
  let v := (f ++ P.word i) ++ b
  have he : (∑ x ∈ Y, heavy A b C (A.evalFrom x f) (P.word i)) =
      ((A.hits Y v T).card : ℝ) := by
    simpa only [v,T,heavy,DFA.evalFrom_of_append] using A.sum_flag_hits Y T v
  rw [he]
  have hh := A.card_hits_add_card_act_le Y T v []
  rw [List.append_nil,DFA.act_nil] at hh
  have h' : (A.hits Y v T).card ≤ T.card + (Y.card - (A.act Y v).card) := by omega
  have hz := (Nat.cast_le.mpr h' : ((A.hits Y v T).card:ℝ) ≤ _)
  rw [Nat.cast_add] at hz
  exact hz.trans (add_le_add (Rowan.largeTargets_bound A b hC) (hl i))

theorem hamming {D : ℝ} {f g : List ι} (hC : 0 < C)
    (hl : ∀ i, (↑(Y.card - (A.act Y ((f ++ P.word i) ++ b)).card):ℝ) ≤ D)
    (he : 0 ≤ ε)
    (h : ∀ x ∈ Y, U.mean (apart A (A.evalFrom x f) (A.evalFrom x g)) ≤
      ε + P.mean (heavy A b C (A.evalFrom x f))) :
    U.mean (fun v => ((Y.filter fun x =>
      A.evalFrom x (f++v) ≠ A.evalFrom x (g++v)).card : ℝ)) ≤
        n*ε + (n/(C:ℝ) + D) := by
  have heq (v : List ι) :
      ((Y.filter fun x => A.evalFrom x (f++v) ≠ A.evalFrom x (g++v)).card : ℝ) =
        ∑ x ∈ Y, apart A (A.evalFrom x f) (A.evalFrom x g) v := by
    simp only [apart,DFA.evalFrom_of_append]
    rw [← mul_one (↑(Finset.card _) : ℝ),← nsmul_eq_mul,← Finset.sum_const, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split
    · exact (flag_of_true (by assumption)).symm
    exact (flag_of_false (by assumption)).symm
  simp_rw [heq]
  unfold Draw.mean
  rw [FiniteLaw.mean_sum U.law Y
    (fun x i => apart A (A.evalFrom x f) (A.evalFrom x g) (U.word i))]
  refine (Finset.sum_le_sum h).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const,nsmul_eq_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (Y.card_le_univ.trans_eq (Fintype.card_fin n))) he) (heavy_sum f hC hl)

end Cerny.Short
