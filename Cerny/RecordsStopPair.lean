module

public import Cerny.RecordsStopRoute
public import Cerny.ChartLazy

/-!
# Stopped product. Two independent returns

A label reached only from weak origins in one draw and from no
strong origin in the other is charged to a trajectory entering the
small complement of the strong image. A deterministic pair attains
the resulting estimate simultaneously in both directions.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

def uncovered (A : DFA ι (Fin n)) (G : Draw ι) (V T : Finset (Fin n))
    (i j : G.Ω) := A.act V (G.word i) \ A.act T (G.word j)

namespace Route

variable (g : Route A Y G B d ρ)
include g

theorem uncovered_mean (hV : V ⊆ Y) (hT : T ⊆ Y) {k : ℕ}
    (hk : Y.card - T.card ≤ k) (j : G.Ω) :
    G.law.mean (fun i => ((uncovered A G V T i j).card : ℝ)) ≤
      V.card * (ρ + (2 * d + ((k + d : ℕ) : ℝ)) / Y.card) := by
  let t := Y \ A.act T (G.word j)
  have hsub := (A.act_mono hT (G.word j)).trans (g.returns j)
  have hsmall : t.card ≤ k + d := by
    unfold t
    rw [Finset.card_sdiff_of_subset hsub]
    have hs := (A.loss_subset hT (G.word j)).trans (g.loss j)
    omega
  have hle (i : G.Ω) : (uncovered A G V T i j).card ≤ (A.hits V (G.word i) t).card := by
    apply le_trans _ (A.card_act_le _ (G.word i))
    apply Finset.card_le_card
    intro y hy
    obtain ⟨hi, hj⟩ := Finset.mem_sdiff.mp hy
    have hm := g.returns i (A.act_mono hV _ hi)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_image.mpr ⟨x, A.mem_hits.mpr ⟨hx, Finset.mem_sdiff.mpr ⟨hm, hj⟩⟩, rfl⟩
  apply ((G.law.mean_mono (fun i => Nat.cast_le.mpr (hle i))).trans (g.hits V t)).trans
  gcongr

theorem pair (hV : V ⊆ Y) (hT : T ⊆ Y) {k : ℕ}
    (hk : Y.card - T.card ≤ k) :
    ∃ i j : G.Ω,
      ((uncovered A G V T i j ∪ uncovered A G V T j i).card : ℝ) ≤
        2 * (ρ + (2 * d + ((k + d : ℕ) : ℝ)) / Y.card) * V.card := by
  let f (i j : G.Ω) := ((uncovered A G V T i j).card : ℝ)
  let c := ρ + (2 * d + ((k + d : ℕ) : ℝ)) / Y.card
  have hb : G.law.mean (fun j => G.law.mean (fun i => f i j)) ≤ V.card * c :=
    G.law.mean_le (g.uncovered_mean hV hT hk)
  obtain ⟨⟨i, j⟩, hi⟩ := (G.law.prod G.law).exists_le_mean
    (fun s => f s.1 s.2 + f s.2 s.1)
  rw [FiniteLaw.mean_prod] at hi
  simp only [FiniteLaw.mean_add] at hi
  rw [G.law.mean_comm G.law f] at hi
  refine ⟨i, j, le_trans ?_ (hi.trans ?_)⟩
  · unfold f
    exact_mod_cast Finset.card_union_le _ _
  · change _ ≤ 2 * c * V.card
    linarith only [hb]

end Route

end Cerny.Rowan
