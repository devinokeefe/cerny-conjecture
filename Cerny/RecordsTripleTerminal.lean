module

public import Cerny.RecordsTripleData
public import Cerny.RecordsTripleLift

/-! # Ratio three. Physical calibration and retention through D. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

open Chart

variable {D₀ m H : ℕ} {τ c p₀ ε : ℝ}

theorem terminal
    (g : Route A Y G B D₀ τ) (ht : thinOn A Y G 3 e) (he : 0 ≤ e)
    (hw : A.PriceMinimizer p₀ w) (hp : 0 ≤ p₀)
    (hb : 0 < c) (hc : c * (Y.card:ℝ) = A.rank w)
    (hr : |c⁻¹ - 3| ≤ 1/10)
    (hB : B ≤ H) (hF : ∀ j, ((G.append F).word j).length ≤ H)
    (hzero : ∀ x ∉ Y, (c • row A Y (G.append F)) x = 0)
    (hcost : 2 * (p₀ * ((↑(L+B):ℝ) + w.length + H) + n * τ) ≤ E)
    (hmiss : 35 * (2*D₀ + E) + 6*(p₀*D.length) + 6*D₀ ≤ M) :
    ∃ C, Terminal A Y D (c • row A Y G) (c • row A Y (G.append F))
      G.law C L M E e := by
  have h₁ := reads (G:=G) (T:=L+B) (B:=H) hw hp g.nonempty hb hc g.mix (fun i => (g.room i).trans hB) g.nonneg hcost
  have h₂ := reads (G:=G.append F) (T:=L+B) (B:=H) hw hp g.nonempty hb hc (g.mix.append F.law F.word) hF g.nonneg hcost
  have hrs : |c⁻¹ - ((3:ℕ):ℝ)| ≤ 1/10 := by simpa using hr
  have hclose : (∑ x, |c⁻¹ * (c • row A Y G) x - setRow Y x|) ≤ 2*(D₀:ℝ) := by
    simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ hb.ne']
    exact g.close
  have hstart := h₁ [] (Nat.zero_le _)
  rw [List.nil_append] at hstart
  have hi := Weight.input_of_deviation (Y:=Y) (A:=A) (a:=w) (p:=c • row A Y G) (δ:=1) (inv_pos.mpr hb) hrs zero_lt_one hclose hstart
  have hgood : Weight.good A Y (c • row A Y G) w 3 1 ⊆ A.fullImage w :=
    fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  obtain ⟨C,hC⟩ := retain (G:=G) (A:=A) (D:=D) (L:=L) (ρ:=c • row A Y G) (ρ':=c • row A Y (G.append F)) hi hgood (hw.loss_image D) g ht he h₁ h₂ (row_zero g) hzero
  refine ⟨C, ⟨hC.mem,hC.card,hC.disjoint,hC.actual,?_,hC.pair,hC.test,hC.test'⟩⟩
  intro i
  apply (hC.miss i).trans
  rw [show Weight.penalty 3 1 = 35 by norm_num [Weight.penalty]]
  exact hmiss

/-- Finite first-tree input. D only contributes to missing labels and
does not enter the price charged to each separate weighted test. -/
theorem prepare (g : Route A Y G B D₀ τ) (ht : thinOn A Y G 3 e)
    (hw : A.PriceMinimizer p₀ w) (hp : 0 ≤ p₀)
    (hn : 0 < (n:ℝ)) (he : 0 < e) (he' : e ≤ 1) (hd : 1 ≤ d)
    (hc : c * (Y.card:ℝ) = A.rank w) (hclose : |c-1/3| ≤ 1/300)
    (hr : |c⁻¹ - 3| ≤ 1/10) (hsparse : 402 * D₀ * d ≤ e^2 * n)
    (harrival : τ + 2/(A.rank w:ℝ) ≤ d/n)
    (hB : (m+1)*B ≤ H)
    (hshort : ∀ v : List ι, v.length ≤ H → (↑(Y.card - (A.act Y v).card) : ℝ) ≤ e*n)
    (hε : 0 ≤ ε)
    (hinit : 2 * (τ + (2*D₀ + (↑((m+4)*D₀):ℝ)) / Y.card) ≤ ε)
    (hsmall : ε^m * n < 1)
    (hcost : 2 * (p₀ * ((↑(L+B):ℝ) + w.length + H) + n * τ) ≤ E)
    (hmiss : 35 * (2*D₀ + E) + 6*(p₀*D.length) + 6*D₀ ≤ M) :
    ∃ ρ ρ' Z U h C, Data A Y G ρ ρ' Z U h H (4*2^(m+1)) e d ∧
      Terminal A Y D ρ ρ' G.law C L M E e := by
  have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (A.rank_pos w)
  obtain ⟨F,hF,Z,U,h,hdata⟩ :=
    data g hn he he' hd hpos hc hclose hsparse harrival hB hshort hε hinit hsmall
  have hB' : B ≤ H := (Nat.le_mul_of_pos_left B (by omega : 0 < m+1)).trans hB
  have hb : 0 < c := by linarith only [hclose,neg_le_abs (c-1/3)]
  obtain ⟨C,hC⟩ := terminal g ht he.le hw hp hb hc hr hB' hF hdata.outside' hcost hmiss
  exact ⟨_,_,Z,U,h,C,hdata,hC⟩

end Cerny.Triple

