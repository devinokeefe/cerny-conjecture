module

public import Cerny.RecordsStopIterate
public import Cerny.CorrectionTV

/-!
# Stopped product. A positive floor on the common support

Every realization maps the whole chart into the retained set. The
averaged count row vanishes elsewhere. Neither assertion requires
discarding any probability-zero outcomes.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

namespace Route

variable (g : Route A Y G B d ρ)
include g

theorem to_floor {c : ℝ} (hu : U ⊆ Y) (hc : 0 < c)
    (hlo : ∀ x ∈ U, c ≤ row A Y G x) (hret : ∀ i, A.act Y (G.word i) ⊆ U) :
    Floor A Y U G (row A Y G) B c (2*d) ρ := by
  have hz (x : Fin n) (hx : x ∉ U) : row A Y G x = 0 := by
    have he (i : G.Ω) : counts A Y (G.word i) x = 0 :=
      counts_zero_outside (fun hy => hx (hret i hy))
    simp only [row, meanCounts, he, FiniteLaw.mean_const]
  refine ⟨g.nonempty, hu, hc, hlo, hz, row_mass .., ?_, g.room, hret,
    fun x => (meanCounts_eq A g.nonempty _ _ x).symm, ?_⟩
  · apply le_trans _ g.close
    apply Finset.sum_le_sum
    intro x _
    by_cases hx : x ∈ U
    · rw [flag_of_true hx, setRow, ite_eq_left (hu hx)]
    · rw [hz x hx, flag_of_false hx, sub_zero, abs_zero]
      exact abs_nonneg _
  · intro x
    rw [wordLaw_eq]
    exact g.mix.one_to_law _ _

theorem floor_mixer {t : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (h : 2 * (ρ + (2 * d + (((t + 4) * d : ℕ) : ℝ)) / Y.card) ≤ a)
    (hsmall : a^t * n < 1) :
    ∃ F : Draw ι, ∃ U ⊆ Y,
      (∀ i, (F.word i).length ≤ t * B) ∧
      Y.card - U.card ≤ (t + 4) * d ∧
      Floor A Y U (G.append F) (row A Y (G.append F)) ((t+1)*B)
        (1 / (2:ℝ)^(t+1)) (2 * (((t + 1) * d : ℕ) : ℝ)) ρ := by
  obtain ⟨F,T,V,s⟩ := g.stages ha h (le_refl t)
  have hV : V = ∅ := by
    have he : V.card < 1 := by exact_mod_cast s.shrink.trans_lt hsmall
    exact Finset.card_eq_zero.mp (by omega)
  refine ⟨F,T,s.good,s.suffix,s.miss,
    s.route.to_floor s.good (by positivity) s.floor ?_⟩
  intro i
  simpa only [hV, Finset.union_empty] using s.cover i

end Route

end Cerny.Rowan
