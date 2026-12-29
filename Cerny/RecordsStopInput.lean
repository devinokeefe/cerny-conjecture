module

public import Cerny.RecordsStopFloor
public import Cerny.RecordsStopExcess

/-!
# Rowan (1). The floor row with the price excess estimate

The floor mixer is an independent suffix after the original return
law. The same suffix length bound can be used in the terminal test.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

theorem Floor.excess {c D : ℝ} {R : Finset (Fin n)} {p₀ : ℝ}
    (g : Floor A Y U G (row A Y G) B c D ρ)
    (hm : Mixer A G.law G.word ρ) (hR : R.Nonempty) (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ p₀ * v.length) :
    let b := (Y.card : ℝ) / R.card
    Excess A (row A Y G) B b (b * p₀) (Y.card * ρ) := by
  intro b
  have hr : (R.card : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.card_pos.mpr hR)).ne'
  have he : 1 * (Y.card : ℝ) = b * R.card := by
    rw [one_mul]
    exact (div_mul_cancel₀ _ hr).symm
  simpa only [one_smul, one_mul] using excess_scaled g.nonempty hR hm g.room
    zero_le_one (show 0 ≤ b by unfold b; positivity) he hp hprice

theorem Route.input {t : ℕ} {a : ℝ} {R : Finset (Fin n)} {p₀ : ℝ}
    (g : Route A Y G B d ρ) (ha : 0 ≤ a)
    (h : 2 * (ρ + (2 * d + (((t + 4) * d : ℕ) : ℝ)) / Y.card) ≤ a)
    (hsmall : a^t * n < 1) (hR : R.Nonempty) (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ p₀ * v.length) :
    ∃ F : Draw ι, ∃ U ⊆ Y,
      let p := row A Y (G.append F)
      let b := (Y.card : ℝ) / R.card
      let C := (t+1)*B
      (∀ i, (F.word i).length ≤ t * B) ∧
      Y.card - U.card ≤ (t + 4) * d ∧
      Floor A Y U (G.append F) p C (1 / (2:ℝ)^(t+1)) (2 * (((t+1)*d : ℕ) : ℝ)) ρ ∧
      Excess A p C b (b * p₀) (Y.card * ρ) := by
  obtain ⟨F,U,hU,hF,hl,hf⟩ := g.floor_mixer ha h hsmall
  exact ⟨F,U,hU,hF,hl,hf,hf.excess (g.mix.append F.law F.word) hR hp hprice⟩

end Cerny.Rowan
