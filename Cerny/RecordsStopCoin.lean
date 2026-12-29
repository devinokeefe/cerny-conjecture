module

public import Cerny.RecordsStopPair

/-!
# Stopped product. Averaging the two extensions

The support bound covers all sampled words, including outcomes with
zero weight. Every strong output has a strong input in at least one
of the two branches.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def coin (G : Draw ι) (i j : G.Ω) : Draw ι where
  Ω := Bool
  finite := inferInstance
  law := FiniteLaw.fairCoin
  word b := if b then G.word i else G.word j

theorem row_append (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G F : Draw ι) (x : Fin n) :
    row A Y (G.append F) x =
      F.law.mean (fun i => A.pushRow (F.word i) (row A Y G) x) := by
  change (G.append F).mean (fun w => counts A Y w x) = _
  rw [Draw.mean_append]
  simp only [row, push_meanCounts, meanCounts]
  exact G.law.mean_comm F.law (fun i j => counts A Y (G.word i ++ F.word j) x)

theorem row_coin (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G F : Draw ι)
    (i j : G.Ω) (x : Fin n) :
    row A Y (G.append (F.append (coin G i j))) x =
      (A.pushRow (G.word i) (row A Y (G.append F)) x +
       A.pushRow (G.word j) (row A Y (G.append F)) x) / 2 := by
  have he : row A Y (G.append (F.append (coin G i j))) x =
      row A Y ((G.append F).append (coin G i j)) x := by
    change (G.append (F.append (coin G i j))).mean (fun w => counts A Y w x) =
      ((G.append F).append (coin G i j)).mean (fun w => counts A Y w x)
    simp only [Draw.mean_append, List.append_assoc]
  rw [he, row_append]
  change FiniteLaw.fairCoin.mean (fun b => A.pushRow ((coin G i j).word b) _ x) = _
  rw [FiniteLaw.mean_fairCoin]
  rfl

theorem coin_lower {c : ℝ} (h : ∀ x ∈ T, c ≤ row A Y (G.append F) x)
    (i j : G.Ω) :
    ∀ x ∈ A.act T (G.word i) ∪ A.act T (G.word j),
      c / 2 ≤ row A Y (G.append (F.append (coin G i j))) x := by
  intro x hx
  rw [row_coin]
  have hn := row_nonneg A Y (G.append F)
  apply div_le_div_of_nonneg_right _ (by norm_num)
  rcases Finset.mem_union.mp hx with h₁ | h₂
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁
    exact ((h a ha).trans (push_ge A hn (G.word i) a)).trans
      (le_add_of_nonneg_right (push_nonneg A hn (G.word j) _))
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₂
    exact ((h a ha).trans (push_ge A hn (G.word j) a)).trans
      (le_add_of_nonneg_left (push_nonneg A hn (G.word i) _))

theorem coin_coverage (h : ∀ s, A.act Y ((G.append F).word s) ⊆ T ∪ V)
    (i j : G.Ω) :
    ∀ s, A.act Y ((G.append (F.append (coin G i j))).word s) ⊆
      (A.act T (G.word i) ∪ A.act T (G.word j)) ∪
        (uncovered A G V T i j ∪ uncovered A G V T j i) := by
  rintro ⟨u, v, b⟩
  change A.act Y (G.word u ++ (F.word v ++ (coin G i j).word b)) ⊆ _
  rw [← List.append_assoc, DFA.act_append]
  apply (A.act_mono (h (u,v)) _).trans
  cases b <;> simp only [coin, uncovered, DFA.act, Finset.image_union, Bool.false_eq_true,
    ↓reduceIte] <;> grind

end Cerny.Rowan
