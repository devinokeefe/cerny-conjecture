module

public import Cerny.RecordsTripleBad

/-! # Ratio three. The two reference rows for the finite tree. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}


open Chart

variable {D₀ m H : ℕ} {τ c ε : ℝ}

theorem row_zero (g : Route A Y G B D₀ τ) (x : Fin n) (hx : x ∉ Y) :
    (c • row A Y G) x = 0 := by
  have he (i : G.Ω) : counts A Y (G.word i) x = 0 :=
    counts_zero_outside (fun hy => hx (g.returns i hy))
  simp only [Pi.smul_apply,smul_eq_mul,row,meanCounts,he,FiniteLaw.mean_const,mul_zero]

theorem data (g : Route A Y G B D₀ τ) (hn : 0 < (n:ℝ))
    (he : 0 < e) (he' : e ≤ 1) (hd : 1 ≤ d)
    (hr : 0 < r) (hc : c * (Y.card:ℝ) = r)
    (hclose : |c-1/3| ≤ 1/300)
    (hsparse : 402 * D₀ * d ≤ e^2 * n)
    (harrival : τ + 2/r ≤ d/n)
    (ht : (m+1)*B ≤ H)
    (hshort : ∀ v : List ι, v.length ≤ H → (↑(Y.card - (A.act Y v).card) : ℝ) ≤ e*n)
    (hε : 0 ≤ ε)
    (hinit : 2 * (τ + (2*D₀ + (↑((m+4)*D₀):ℝ)) / Y.card) ≤ ε)
    (hsmall : ε^m * n < 1) :
    ∃ F : Draw ι, (∀ i, ((G.append F).word i).length ≤ H) ∧
      ∃ Z U h, Data A Y G (c • row A Y G) (c • row A Y (G.append F))
        Z U h H (4*2^(m+1)) e d := by
  have hc' : 1/4 ≤ c := by linarith only [hclose,neg_le_abs (c-1/3)]
  have hcn : 0 ≤ c := by linarith only [hc']
  have hcu : c ≤ 1 := by linarith only [hclose,le_abs_self (c-1/3)]
  have hd' := zero_lt_one.trans_le hd
  obtain ⟨U,hU,hu,hgood,hsingle⟩ := exceptional g he' hcn hcu hclose
  obtain ⟨F,Z,hZ,_,_,hf⟩ := g.floor_mixer hε hinit hsmall
  obtain ⟨i₀⟩ := (G.append F).law.exists_sample
  have hh : B ≤ H := (Nat.le_mul_of_pos_left B (by omega : 0 < m+1)).trans ht
  have hl (i) := (g.room i).trans hh
  have hl' (i) := (hf.room i).trans ht
  have ht' : U.card*d ≤ e*n := by
    apply le_of_mul_le_mul_right _ he
    linarith only [mul_le_mul_of_nonneg_right hu hd'.le,hsparse]
  have hab (S : Finset (Fin n)) (hS : (∑ x ∈ S,(c • row A Y G) x) ≤ 2) (y : Fin n) :=
    (arrival g hr hc hS y).trans harrival
  refine ⟨F,hl', Z,U,(G.append F).word i₀, ?_, ?_, row_zero g, ?_, by positivity, ?_, hZ,
    hf.maps i₀,hU, ?_, hgood,hsingle,?_,?_,g.returns,hl,hl' i₀,
    fun i => hshort _ (hl i), hshort _ (hl' i₀)⟩
  · exact fun x => mul_nonneg hcn (row_nonneg ..)
  · exact fun x => mul_nonneg hcn (row_nonneg ..)
  · intro x hx
    simp [hf.outside x (fun h => hx (hZ h))]
  · intro x hx
    rw [Pi.smul_apply,smul_eq_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_ofNat,
      one_div,mul_inv]
    simpa only [one_div] using mul_le_mul hc' (hf.floor x hx) (by positivity) hcn
  · exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hd).trans ht'
  · exact fun S _ hS y _ => hab S hS y
  · intro S _ hS
    have hu' := G.law.prob_exists_le_sum U (fun y i => A.evalFrom y (G.word i) ∈ S)
    apply hu'.trans
    apply (Finset.sum_le_sum (fun y _ => hab S hS y)).trans
    rw [Finset.sum_const,nsmul_eq_mul, ← mul_div_assoc]
    exact (div_le_iff₀ hn).mpr ht'

end Cerny.Triple

