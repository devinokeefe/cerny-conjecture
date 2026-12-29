module

public import Cerny.RecordsStopStage

/-!
# Stopped product. Iterating the two-return reduction
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

namespace Route

variable (g : Route A Y G B d ρ) {k t : ℕ} {a : ℝ}
include g

theorem advance (s : Stage A Y G F T V k B d ρ a) (ha : 0 ≤ a)
    (h : 2 * (ρ + (2 * d + (((k + 4) * d + d : ℕ) : ℝ)) / Y.card) ≤ a) :
    ∃ H T' V', Stage A Y G H T' V' (k+1) B d ρ a := by
  obtain ⟨i, j, hij⟩ := g.pair s.weak s.good s.miss
  let H := F.append (coin G i j)
  let T' := A.act T (G.word i) ∪ A.act T (G.word j)
  let V' := uncovered A G V T i j ∪ uncovered A G V T j i
  have good (u : G.Ω) := (A.act_mono s.good (G.word u)).trans (g.returns u)
  have weak (u : G.Ω) := (A.act_mono s.weak (G.word u)).trans (g.returns u)
  refine ⟨H, T', V', g.extend_route s i j, ?_, Finset.union_subset (good i) (good j),
    Finset.union_subset (Finset.sdiff_subset.trans (weak i)) (Finset.sdiff_subset.trans (weak j)),
    ?_, ?_, ?_, coin_coverage s.cover i j⟩
  · rintro ⟨u,b⟩
    change (F.word u ++ (coin G i j).word b).length ≤ _
    rw [List.length_append, Nat.succ_mul]
    exact Nat.add_le_add (s.suffix u) (by cases b; exact g.room j; exact g.room i)
  · have hm := s.miss
    have hl := (A.loss_subset s.good (G.word i)).trans (g.loss i)
    have ht : (A.act T (G.word i)).card ≤ T'.card :=
      Finset.card_le_card Finset.subset_union_left
    rw [show k + 1 + 4 = k + 4 + 1 by omega, Nat.succ_mul]
    omega
  · rw [pow_succ', mul_assoc]
    exact hij.trans (mul_le_mul h s.shrink (Nat.cast_nonneg _) ha)
  · intro x hx
    apply le_trans _ (coin_lower s.floor i j x hx)
    exact le_of_eq (by rw [pow_succ _ (k + 1)]; ring)

theorem stages (ha : 0 ≤ a)
    (h : 2 * (ρ + (2 * d + (((t + 4) * d : ℕ) : ℝ)) / Y.card) ≤ a)
    (hk : k ≤ t) : ∃ F T V, Stage A Y G F T V k B d ρ a := by
  induction k with
  | zero => exact g.init _
  | succ k ih =>
    obtain ⟨F,T,V,hs⟩ := ih (by omega)
    apply g.advance hs ha
    have hh : (k + 4) * d + d ≤ (t + 4) * d := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    apply le_trans _ h
    gcongr

end Route

end Cerny.Rowan
