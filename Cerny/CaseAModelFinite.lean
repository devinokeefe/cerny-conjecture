module

public import Cerny.CaseAModelLive
public import Cerny.RecordsModelPrepared
public import Cerny.RecordsFourDisperse
public import Cerny.FourStable

/-! # The dispersed subspace of a large selector kernel -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

variable {n B d t : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {b D : List ι} {G : Draw ι} {ρ ζ α C : ℝ}

theorem prepare_active {Y : Finset (Fin n)}
    {V : Submodule ℚ (Fin n → ℚ)} {J : List ι}
    (hs : Y.card < 2*(carrier V).card) (hv : carrier V ⊆ Y)
    (hl : Y.card - (A.act Y J).card ≤ t*d)
    (hd : 4*(t*d) ≤ Y.card) :
    0 < finrank ℚ (V.map (push ℚ A J)) := by
  let W := V.map (push ℚ A J)
  have hm := missing_map (A:=A) hv J
  have hcard := card_le_card hv
  have hc : 0 < (carrier W).card := by unfold W; omega
  obtain ⟨x,hx⟩ := card_pos.mp hc
  obtain ⟨v,hv,hne⟩ := mem_carrier.mp hx
  have hne' : (⟨v,hv⟩ : W) ≠ 0 := by
    intro he
    exact hne (congrArg (fun b : W => (b : Fin n → ℚ) x) he)
  let _ : Nontrivial W := ⟨_,_,hne'⟩
  exact Module.finrank_pos

theorem prepare_finite
    (g : Route A (A.fullImage b) G B d ρ)
    (hl : (((A.fullImage b) \ possible (A.fullImage b) (Null A D)).card : ℝ) ≤
      2*((A.fullImage b).card*ρ + 4*d))
    (ht : (100*(ρ + (d+1:ℝ)/(A.fullImage b).card))^t*n < 1)
    (hs : 100*(t+1:ℝ)*((A.fullImage b).card*ρ + d + 1) ≤ (A.fullImage b).card)
    (hlen : b.length + t*B ≤ powerBudget n (2-10*ζ))
    (hlive : α*n ≤ (A.act (A.fullImage b) D).card) (hp : 0 < α)
    (hc : 1000*(t+1:ℝ) ≤ C*α)
    (he : (A.fullImage b).card*ρ + d + 1 ≤ (powerBudget n (1-4*ζ) : ℝ)) :
    ∃ J W, Prepared A (A.fullImage b) (b++J) W D (powerBudget n (1-4*ζ)) C α ζ := by
  let Y := A.fullImage b
  let V := Four.null ℚ A Y D
  have hv : carrier V ⊆ Y := carrier_null .. 
  have hρ := g.nonneg
  have hy : 0 < (Y.card:ℝ) := g.positive
  have hpos : 0 ≤ (Y.card:ℝ)*ρ := by positivity
  change 100*(t+1:ℝ)*(Y.card*ρ+d+1) ≤ Y.card at hs
  change ((Y \ possible Y (Null A D)).card:ℝ) ≤ 2*(Y.card*ρ + 4*d) at hl
  have h₀ := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) hpos
  have h₁ := mul_nonneg (Nat.cast_nonneg t : (0:ℝ) ≤ t) (Nat.cast_nonneg d : (0:ℝ) ≤ d)
  have h₂ : 4*(t*d) ≤ Y.card := by
    have he' : 4*((t:ℝ)*d) ≤ Y.card := by
      linarith only [hs,hpos,h₀,h₁,Nat.cast_nonneg t (α:=ℝ),Nat.cast_nonneg d (α:=ℝ)]
    exact_mod_cast he'
  have hcar : Y.card < 2*(carrier V).card := by
    have hmiss : 2*((Y \ possible Y (Null A D)).card:ℝ) < Y.card := by
      linarith only [hs,hl,hpos,h₀,h₁,Nat.cast_nonneg t (α:=ℝ),Nat.cast_nonneg d (α:=ℝ)]
    have hm : 2*(Y \ possible Y (Null A D)).card < Y.card := by exact_mod_cast hmiss
    unfold V
    rw [rational_carrier]
    have hem := le_card_sdiff (possible Y (Null A D)) Y
    omega
  have hstable : ChartStable A Y V := fun _ hh _ hx => null_push hx hh
  obtain ⟨J,hJ,hr⟩ := Four.disperse g hv hcar hstable ht hs
  let W := V.map (push ℚ A J)
  have hw : W ≤ V := by
    rintro _ ⟨b,hb,rfl⟩
    exact hstable J hJ.2.1 _ hb
  have hd : α*n ≤ Y.card :=
    hlive.trans (Nat.cast_le.mpr (A.card_act_le _ _))
  refine ⟨J,W,?_,hd,?_,prepare_active hcar hv hJ.2.2 h₂,
    (carrier_mono hw).trans hv, (stable_null ℚ A b D).suffix J, ?_,hw,hlive⟩
  · rw [List.length_append]
    exact (Nat.add_le_add_left hJ.1 _).trans hlen
  · rw [DFA.fullImage_append]
    exact hJ.2.1
  intro S
  let x := (finrank ℚ (spaceOn W S):ℝ)
  let y := (finrank ℚ W:ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have hy' : 0 ≤ y := Nat.cast_nonneg _
  apply le_of_mul_le_mul_left _ hp
  change α * ((n:ℝ)*x) ≤ α*(C*y*(S.card+(powerBudget n (1-4*ζ):ℝ)))
  change Y.card*ρ + d + 1 ≤ (powerBudget n (1-4*ζ):ℝ) at he
  calc
    _ = (α*n)*x := by ring
    _ ≤ Y.card*x := mul_le_mul_of_nonneg_right hd hx
    _ ≤ 1000*(t+1:ℝ)*(S.card+Y.card*ρ+d+1)*y := hr S
    _ = 1000*(t+1:ℝ)*(S.card+(Y.card*ρ+d+1))*y := by ring
    _ ≤ C*α*(S.card+(powerBudget n (1-4*ζ):ℝ))*y :=
      mul_le_mul_of_nonneg_right (mul_le_mul hc (add_le_add le_rfl he)
        (by positivity) (le_trans (by positivity) hc)) hy'
    _ = _ := by ring

end Cerny.Model
