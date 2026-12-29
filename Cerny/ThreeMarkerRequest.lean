module

public import Cerny.RecordsTripleInput
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# First tree (3)–(7). Restricted preimages and requests

The menu is chosen before any test v. The requests are subsets C
of the range of h. There are at most (2K+1)n^(2K) possibilities
because of the floor on ρ'.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Stat Diffuse Finset
open scoped Classical

variable {n K B : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {X Y S Z T B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h u v w : List ι}

def candidates (n K : ℕ) := (range (2*K+1)).biUnion fun k =>
  (univ : Finset (Fin n)).powersetCard k

theorem mem_candidates : S ∈ candidates n K ↔ S.card ≤ 2*K := by
  simp [candidates,mem_powersetCard]

theorem card_candidates (hn : 1 ≤ n) :
    (candidates n K).card ≤ (2*K+1)*n^(2*K) := by
  apply le_trans card_biUnion_le
  calc
    _ ≤ ∑ _i ∈ range (2*K+1), n^(2*K) := by
      apply sum_le_sum
      intro i hi
      rw [card_powersetCard, card_univ, Fintype.card_fin]
      exact (Nat.choose_le_pow n i).trans
        (Nat.pow_le_pow_right hn (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    _ = _ := by rw [sum_const,card_range,smul_eq_mul]

def fits (ρ : Fin n → ℝ) (S : Finset (Fin n)) : Prop :=
  |(∑ x ∈ S, ρ x) - 1| ≤ 1/100

theorem fits.le_two (hS : fits ρ S) : ∑ x ∈ S, ρ x ≤ 2 := by
  linarith only [(abs_le.mp hS).2]

theorem hits_suffix (hw : A.act Y w ⊆ Z) (v : List ι) (T : Finset (Fin n)) :
    A.hits Y w (A.hits Z v T) = A.hits Y (w++v) T := by
  ext x
  simp only [DFA.mem_hits,DFA.evalFrom_of_append]
  exact and_congr_right fun hx => and_iff_right (hw (A.mem_act.mpr ⟨x,hx,rfl⟩))

theorem hits_mono (h : X ⊆ Y) : A.hits X w T ⊆ A.hits Y w T := by
  intro y hy
  obtain ⟨hx,ht⟩ := A.mem_hits.mp hy
  exact A.mem_hits.mpr ⟨h hx,ht⟩

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
include a

theorem floor_test (ht : fits ρ' (A.hits Y v T)) :
    A.hits Z v T ∈ candidates n K := by
  have hk : 0 < (K:ℝ) := Nat.cast_pos.mpr a.positive
  have hm : ((A.hits Z v T).card:ℝ) * (1/(K:ℝ)) ≤ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ ht.le_two
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (hits_mono a.inside)
      (fun i _ _ => a.nonneg' i))
    exact sum_le_sum fun i hi => a.floor _ (A.mem_hits.mp hi).1
  rw [← mul_div_assoc, mul_one, div_le_iff₀ hk] at hm
  exact mem_candidates.mpr (by exact_mod_cast hm)

theorem three (hs : S ⊆ Y) (hfit : fits ρ S) (hreg : Disjoint S B₀) : S.card = 3 := by
  have hm (x) (hx : x ∈ S) := abs_lt.mp
    (a.close x (hs hx) (fun h => disjoint_left.mp hreg hx h))
  have h₁ : ∑ _x ∈ S, (3/10:ℝ) ≤ ∑ x ∈ S, ρ x :=
    sum_le_sum fun x hx => by linarith only [(hm x hx).1]
  have h₂ : ∑ x ∈ S, ρ x ≤ ∑ _x ∈ S, (4/10:ℝ) :=
    sum_le_sum fun x hx => by linarith only [(hm x hx).2]
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  have hlo : (2:ℝ) < S.card := by linarith only [(abs_le.mp hfit).1,h₂]
  have hhi : (S.card:ℝ) < 4 := by linarith only [(abs_le.mp hfit).2,h₁]
  have : 2 < S.card := by exact_mod_cast hlo
  have : S.card < 4 := by exact_mod_cast hhi
  omega

end Cerny.Triple.Tree
