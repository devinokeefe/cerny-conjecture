module

public import Cerny.RecordsFourPrice
public import Cerny.RecordsFourCap

/-! # Ratio four. Choosing a stationary terminal with the last price -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

variable {j : List ι}

theorem Price.tests (z : Price A X Y D H M ρ w p₀ b)
    (hx : X.Nonempty) (hg : Refresh A X G j H ρ)
    (hU : ∀ i, (U.word i).length ≤ H) :
    ∃ u T, Tests A (A.act X j) U G u D T H M := by
  let p := b⁻¹ • row A X G
  let e := 4*(p₀*w.length + p₀*H + A.rank w*ρ)
  have hp := z.slope
  have hb := z.positive
  have hρ : 0 ≤ ρ := (FiniteLaw.lone_nonneg _ _).trans (hg.mix A.start A.start)
  have hn (x : Fin n) : 0 ≤ p x := mul_nonneg (inv_nonneg.mpr hb.le) (row_nonneg ..)
  have hm : ∑ x, p x = (A.rank w:ℝ) := by
    simp only [p, Pi.smul_apply, smul_eq_mul, ← mul_sum, row_mass]
    exact z.scale
  have he : Excess A p H 1 p₀ (A.rank w*ρ) := by
    have hs : b⁻¹ * X.card = 1*(A.fullImage w).card := by rw [one_mul]; exact z.scale
    have ha := excess_scaled hx (A.fullImage_nonempty w) hg.mix hg.room
      (inv_nonneg.mpr hb.le) zero_le_one hs hp z.opt.loss_image
    rw [one_mul, z.scale] at ha
    exact ha
  obtain ⟨u,hz⟩ := exists_min A (radius 4) hp p
  obtain ⟨hu,hd⟩ := hz.bounds (radius_pos (by decide)).le (radius_le (by decide))
    hn hm he (z.opt.loss_rank hp)
  have hl : p₀*u.length ≤ e := by
    unfold e
    linarith only [hu, mul_nonneg hp (Nat.cast_nonneg H : (0:ℝ) ≤ H),
      mul_nonneg (Nat.cast_nonneg (A.rank w)) hρ]
  obtain ⟨T,hT⟩ := keep (R:=A.fullImage w) hm (z.opt.loss_rank hp) hl hd
    z.cutoff z.budget
  exact ⟨u, A.act T D, hT.tests hz hx hg hb z.upper hp
    (Nat.cast_pos.mpr (A.rank_pos w)) z.scale z.tiny z.fee hU⟩

end Cerny.Four

