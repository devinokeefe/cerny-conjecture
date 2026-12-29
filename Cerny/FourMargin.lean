module

public import Cerny.RecordsFourPrice

/-! # Ratio four. Last-price scalar and fan requirements -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {S : Sequence.{u}} {p ρ α η : ℝ}

theorem fan_shrink {m k : ℕ} (h : A.FanAt x y R k H) (hle : m ≤ k) :
    A.FanAt x y R m H := by
  obtain ⟨z,f,hl,hx,hy,hf⟩ := h
  refine ⟨z,fun i => f (Fin.castLE hle i),fun _ => hl _,fun _ => hx _,fun _ => hy _,?_⟩
  intro i j he
  exact Fin.ext (congrArg (@Fin.val k) (hf he))

theorem assemble_price
    (hw : A.PriceMinimizer p w) (hp : 0 ≤ p)
    (hX : 0 < (X.card:ℝ)) (hb : (X.card:ℝ) ≤ 41/10*A.rank w)
    (ha : α*n ≤ A.rank w) (hm : 0 < M)
    (hM : (n:ℝ)/M ≤ α/1000*n)
    (hρ : 0 ≤ ρ) (hρ' : A.rank w*ρ ≤ 1/1000000)
    (hH : p*H ≤ 1/1000000)
    (h₁ : p*w.length ≤ α/32000*n)
    (h₂ : p*D.length ≤ α/32000*n)
    (h₃ : ((Kernel.wide A Y D 1).card:ℝ) ≤ α/1000*n)
    (hf : A.Protected (A.fullImage w) H →
      ∀ x y, x ≠ y → A.FanAt x y (A.fullImage w) (2*M+1) H) :
    Price A X Y D H M ρ w p ((X.card:ℝ)/A.rank w) := by
  have hr : 1 ≤ (A.rank w:ℝ) := by exact_mod_cast (show 1 ≤ A.rank w from A.rank_pos w)
  have hr' := zero_lt_one.trans_le hr
  have hs := hw.protected_image hp (show p*H < 1 by linarith only [hH])
  refine ⟨hw,hp,div_pos hX hr',?_,(div_le_iff₀ hr').mpr hb,?_,?_,hm,?_,hs,hf hs,?_⟩
  · rw [inv_div,div_mul_cancel₀ _ hX.ne']
  · linarith only [hρ',mul_le_mul_of_nonneg_right hr hρ]
  · linarith only [hρ',hH]
  · linarith only [h₁,h₂,hM,hH,hρ',ha,hr]
  · have hk : ((Kernel.wide A Y D 1).card:ℝ) ≤ (A.rank w:ℝ)/1000 := by
      linarith only [ha,h₃]
    refine le_trans (mul_le_mul_of_nonneg_left hk (by positivity)) ?_
    rw [← mul_div_assoc,add_mul,one_div,inv_mul_cancel₀ hr'.ne']
    linarith only [hρ']

theorem fee (hn : 1000000 ≤ (n:ℝ)^3) (ht : 0 ≤ ρ)
    (hρ : ρ * (n:ℝ)^4 ≤ 1) (A : DFA ι (Fin n)) (w : List ι) :
    A.rank w*ρ ≤ 1/1000000 := by
  have hr : (A.rank w:ℝ) ≤ n :=
    Nat.cast_le.mpr ((A.rank_le_card w).trans_eq (Fintype.card_fin _))
  apply (mul_le_mul_of_nonneg_right hr ht).trans
  have h := mul_le_mul_of_nonneg_left hn (show 0 ≤ (n:ℝ)*ρ by positivity)
  linarith only [hρ,h]

end Cerny.Four
