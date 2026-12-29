module

public import Cerny.FourMaximal
public import Cerny.RecordsFourCuts

/-!
# Separation (27). One common erasing suffix

At every cut all current rows of the small invariant subspace are
supported on its carrier. Choose a mixer realization retaining at most
the mean number of still reachable coordinates in this carrier.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat
open scoped Classical

variable {n B d t : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {a : List ι} {Y : Finset (Fin n)}
    {G : Draw ι} {ρ q : ℝ} {U W : Submodule R (Fin n → R)}

variable (g : Route A Y G B d ρ) (hg : ∀ i, ∃ v, G.word i = v++a)
    (u : Maximal A Y a W U d)
    (hq : ρ + (10*d)/Y.card ≤ q)
include g hg u hq

theorem contract (t : ℕ) :
    ∃ J, Short A Y (t*B) (t*d) J ∧ (0 < t → ∃ v, J = v++a) ∧
    ∃ S : Finset (Fin n), (S.card:ℝ) ≤ n*q^t ∧
      ∀ b ∈ U, push R A J b ∈ U ∧ supp (push R A J b) ⊆ S := by
  have hq' : 0 ≤ q := by
    have := g.nonneg
    exact le_trans (by positivity) hq
  induction t with
  | zero =>
    refine ⟨[],short_nil,fun h => False.elim ((lt_irrefl _) h),univ,?_,?_⟩
    · simp
    · intro b hb
      rw [push_nil]
      exact ⟨hb,subset_univ _⟩
  | succ t ih =>
    obtain ⟨J,hJ,_,S,hs,hb⟩ := ih
    let E := carrier U
    obtain ⟨i,hi⟩ := G.law.exists_le_mean fun j =>
      ((A.hits S (G.word j) E).card:ℝ)
    let S' := A.act (A.hits S (G.word i) E) (G.word i)
    obtain ⟨v,hv⟩ := hg i
    refine ⟨J++G.word i,Short.next g hJ i,fun _ => ⟨J++v,by simp [hv]⟩,S',?_,?_⟩
    · have hsize : (E.card:ℝ) ≤ 8*d := by exact_mod_cast u.size
      have he : ρ + (2*d + (E.card:ℝ))/Y.card ≤ q := by
        apply le_trans _ hq
        gcongr
        linarith only [hsize]
      have hc : (S'.card:ℝ) ≤ (A.hits S (G.word i) E).card :=
        Nat.cast_le.mpr (A.card_act_le _ _)
      exact ((hc.trans hi).trans (g.hits S E)).trans
        ((mul_le_mul hs he (by have := g.nonneg; positivity) (by positivity)).trans_eq
          (by rw [pow_succ,mul_assoc]))
    intro b hu
    obtain ⟨hv',hs'⟩ := hb b hu
    rw [push_append]
    have hr : push R A (G.word i) (push R A J b) ∈ U := hv.symm ▸ u.stable v _ hv'
    refine ⟨hr,?_⟩
    intro y hy
    have hy' := supp_carrier hr hy
    obtain ⟨z,hz,hzy⟩ := A.mem_act.mp (supp_push hs' (G.word i) hy)
    exact A.mem_act.mpr ⟨z,A.mem_hits.mpr ⟨hz,hzy.symm ▸ hy'⟩,hzy⟩

theorem erase (ht : 0 < t) (hsmall : n*q^t < 1) :
    ∃ J, Short A Y (t*B) (t*d) J ∧ (∃ v, J = v++a) ∧
      ∀ b ∈ U, push R A J b = 0 := by
  obtain ⟨J,hJ,he,S,hs,hb⟩ := contract g hg u hq t
  have h₀ : S.card < 1 := by exact_mod_cast hs.trans_lt hsmall
  have hS : S = ∅ := card_eq_zero.mp (by omega)
  refine ⟨J,hJ,he ht,?_⟩
  intro b hu
  funext x
  exact supp_sub.mp (hb b hu).2 x (by simp [hS])

end Cerny.Four
