module

public import Cerny.RecordsStopCoin

/-!
# Stopped product. Induction for the short floor mixer

At stage k the stronger set has threshold 2^(-k-1). Its missing
count increases by at most d per step, while a possibly overlapping
set of weak labels shrinks geometrically.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {k : ℕ} {a : ℝ}

structure Stage (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G F : Draw ι)
    (T V : Finset (Fin n)) (k B d : ℕ) (ρ a : ℝ) : Prop where
  route : Route A Y (G.append F) ((k + 1)*B) ((k + 1)*d) ρ
  suffix : ∀ i, (F.word i).length ≤ k * B
  good : T ⊆ Y
  weak : V ⊆ Y
  miss : Y.card - T.card ≤ (k + 4) * d
  shrink : (V.card : ℝ) ≤ a^k * n
  floor : ∀ x ∈ T, 1 / (2:ℝ)^(k+1) ≤ row A Y (G.append F) x
  cover : ∀ i, A.act Y ((G.append F).word i) ⊆ T ∪ V

namespace Route

variable (g : Route A Y G B d ρ)
include g

theorem init (a : ℝ) : ∃ F T V, Stage A Y G F T V 0 B d ρ a := by
  let T := Y.filter (fun x => 1/2 ≤ row A Y G x)
  let V := Y \ T
  let F := Draw.pure ([] : List ι)
  have hT : T ⊆ Y := Finset.filter_subset _ _
  have he (s : (G.append F).Ω) : (G.append F).word s = G.word s.1 :=
    List.append_nil _
  refine ⟨F, T, V, ⟨g.nonempty, ?_, ?_, ?_, ?_⟩, ?_, hT, Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
  · intro s
    rw [he]
    exact g.returns s.1
  · intro s
    rw [he, zero_add, one_mul]
    exact g.room _
  · intro s
    rw [he, zero_add, one_mul]
    exact g.loss _
  · exact g.mix.append F.law F.word
  · intro s
    exact Nat.zero_le _
  · have hV : (V.card : ℝ) * (1/2) ≤ 2 * (d : ℝ) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply le_trans _ g.close
      apply (Finset.sum_le_sum (s := V) (g := fun x => |row A Y G x - setRow Y x|) ?_).trans
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => abs_nonneg _)
      intro x hx
      obtain ⟨hy, ht⟩ := Finset.mem_sdiff.mp hx
      have hlt : row A Y G x < 1/2 :=
        lt_of_not_ge (fun he => ht (Finset.mem_filter.mpr ⟨hy, he⟩))
      rw [setRow, ite_eq_left hy]
      linarith only [hlt, neg_le_abs (row A Y G x - 1)]
    have hcard : V.card ≤ 4 * d := by
      exact_mod_cast (show (V.card : ℝ) ≤ 4 * d by linarith only [hV])
    rw [Finset.card_sdiff_of_subset hT] at hcard
    exact hcard
  · rw [pow_zero, one_mul]
    exact Nat.cast_le.mpr ((Finset.card_le_univ V).trans_eq (Fintype.card_fin n))
  · intro x hx
    have hrow : row A Y (G.append F) x = row A Y G x := by
      change (G.append (Draw.pure [])).mean (fun w => counts A Y w x) = _
      simp only [Draw.mean_append, Draw.mean_pure, List.append_nil]
      rfl
    rw [hrow, pow_one]
    exact (Finset.mem_filter.mp hx).2
  · intro s
    rw [he, Finset.union_sdiff_of_subset hT]
    exact g.returns _

theorem extend_route (s : Stage A Y G F T V k B d ρ a) (i j : G.Ω) :
    Route A Y (G.append (F.append (coin G i j))) ((k + 1 + 1)*B) ((k + 1 + 1)*d) ρ := by
  have he (u : G.Ω) (v : F.Ω) (b : Bool) :
      (G.append (F.append (coin G i j))).word (u,v,b) =
      (G.append F).word (u,v) ++ G.word (if b then i else j) := by
    cases b <;> simp [Draw.append, coin]
  refine ⟨g.nonempty, ?_, ?_, ?_, g.mix.append _ _⟩
  · rintro ⟨u,v,b⟩
    erw [he u v b, DFA.act_append]
    exact (A.act_mono (s.route.returns _) _).trans (g.returns _)
  · rintro ⟨u,v,b⟩
    erw [he u v b, List.length_append, Nat.succ_mul (k + 1)]
    exact Nat.add_le_add (s.route.room _) (g.room _)
  · rintro ⟨u,v,b⟩
    erw [he u v b, DFA.act_append, Nat.succ_mul (k + 1)]
    let bit : Bool := b
    have hs := (A.loss_subset (s.route.returns (u,v)) _).trans
      (g.loss (if bit then i else j))
    have hr := s.route.loss (u,v)
    change Y.card - (A.act (A.act Y ((G.append F).word (u,v)))
      (G.word (if bit then i else j))).card ≤ (k + 1) * d + d
    omega

end Route

end Cerny.Rowan
