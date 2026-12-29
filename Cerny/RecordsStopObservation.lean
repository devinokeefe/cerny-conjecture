module

public import Cerny.RecordsStopRecovery

/-!
# Stopped product. One finite observation for the process and the selector
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

theorem Route.observation {K k t L : ℕ} {a b α p₀ : ℝ} {w : List ι}
    (g : Route A Y G B d ρ) (ha : 0 ≤ a)
    (h : 2 * (ρ + (2 * d + (((t + 4) * d : ℕ) : ℝ)) / Y.card) ≤ a)
    (hsmall : a^t * n < 1) (hK : 0 < K) (hk : 1 ≤ k) (hp : 0 ≤ p₀) (hα : 0 < α)
    (hb : b = (Y.card : ℝ) / A.rank w) (hr : |b - (k : ℝ)| ≤ 1 / 10)
    (hprice : ∀ v : List ι, (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p₀ * v.length)
    (hmargin : Margin n B L k K α p₀ (n * ρ) w (A.rank w))
    (hrec : Recovery A Y V K) :
    ∃ U G' p u T,
      Floor A Y U G' p ((t+1)*B) (1 / (2:ℝ)^(t+1)) (2 * (((t+1)*d : ℕ) : ℝ)) ρ ∧
      Readout A Y V p G u T ((t+1)*B) L k K α b ((1+b)*p₀) (n * ρ) (32 * k) := by
  obtain ⟨F,U,_,hF,_,hf,he⟩ := g.input ha h hsmall (A.fullImage_nonempty w) hp hprice
  have hs (j : F.Ω) : (F.word j).length + B ≤ (t+1)*B := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add (hF j) le_rfl
  obtain ⟨u,T,hout⟩ := g.readout hK hk hp hα hb hr hprice hmargin hs
    (show Excess A (row A Y (G.append F)) ((t+1)*B) b (b*p₀) (Y.card * ρ) from
      by rw [hb]; exact he) hrec
  exact ⟨U, G.append F, row A Y (G.append F), u, T, hf, hout⟩

end Cerny.Rowan
