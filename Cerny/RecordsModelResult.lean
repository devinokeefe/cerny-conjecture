module

public import Cerny.RecordsModelClose
public import Cerny.RecordsModelLarge
public import Cerny.RecordsModelEarly
public import Cerny.PhaseModelWindow
public import Cerny.CaseALow

/-!
# Common linear model. The all-ratios contradiction

The ordered bound is used at exponent 20ζ, the physical loss at ζ.
The argument keeps the same chart for both, with an additional fixed
suffix only in the observation game. No ratio is fixed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

variable {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a b w D : List ι} {W : Submodule ℚ (Fin n → ℚ)} {ζ : ℝ}

variable {S : Sequence.{u}}

private theorem choose_scale (P : CaseASequence S) (r : P.PreTwo)
    {p γ : ℝ} (h : P.SmallReturns p γ) :
    ∃ ζ : ℝ, 0 < ζ ∧ 100*ζ ≤ 1 ∧ 40*(20*ζ) ≤ r.ξ ∧
      r.q < 2-(20*ζ)/2 ∧ 40*(20*ζ) ≤ γ := by
  let ζ := min (r.ξ/1000) (min ((2-r.q)/20) (γ/1000))
  have h₁ : ζ ≤ r.ξ/1000 := min_le_left ..
  have h₂ : ζ ≤ min ((2-r.q)/20) (γ/1000) := min_le_right ..
  have hζ : 0 < ζ := lt_min (by have := r.margin; positivity)
    (lt_min (div_pos (sub_pos.mpr r.upper) (by norm_num))
      (div_pos h.positive (by norm_num)))
  exact ⟨ζ,hζ,by linarith only [h₁,r.small],by linarith only [h₁,hζ],
    by linarith only [h₂.trans (min_le_left ..),hζ],
    by linarith only [h₂.trans (min_le_right ..),hζ]⟩

theorem exclude (ht : Four.ScaledTransfer.{u}) (hi : HasInsertion.{u}) (hb : Bound.{u})
    (P : CaseASequence S) (r : P.PreTwo) (hp : HasPrepared P r) : False := by
  obtain ⟨p,hp₀,hp₁⟩ := exists_between P.D.left_lt
  obtain ⟨γ,hγ⟩ := P.small_returns hp₀ hp₁
  obtain ⟨ζ,hζ,hu,hx,hq,hg⟩ := choose_scale P r hγ
  have ho := Four.ordered ht P r hγ (show 0 < 20*ζ by positivity) hx hq hg
  have hx' : 40*ζ ≤ r.ξ := by linarith only [hx,hζ]
  have hl := Four.early_loss P r hζ hx' (by linarith only [hq,hζ])
  obtain ⟨C,α,hc,ha,hprep⟩ := hp hζ hx'
  obtain ⟨K,q,hk,hg'⟩ := margins hζ hu hc ha
  have hcov := cover_cost C (ζ/10) hc (by positivity)
  obtain ⟨_,_,_,_,hrec⟩ := P.D.record
  suffices he : ∀ᶠ _ : ℕ in atTop, False from he.exists.choose_spec
  filter_upwards [ho,hl,hprep,hrec,S.grows.eventually (window hi hζ hu),
    S.grows.eventually hg',S.grows.eventually hcov] with i hlog hloss hpr hr hw hmar hcov'
  obtain ⟨J,W,g⟩ := hpr
  obtain ⟨L,R,hroom,hin⟩ := hw g.length hlog
  obtain ⟨M,hM,hcover⟩ := hcov' (finrank ℚ W) g.active
  have hf : Frame (S.A i) ((S.A i).fullImage (r.first.a i)) (r.first.a i ++ J) W L R
      (powerBudget (S.n i) (2-6*ζ)) (powerBudget (S.n i) (1-4*ζ))
      C α (1/((S.n i:ℝ)^(ζ/10))^20) :=
    ⟨hr.1,hr.2.1,ha,hc,by positivity,g.dense,g.image,hroom,
      fun v hv => Nat.le_floor (hloss v hv),
      g.active,g.base,g.stable,g.disperse,hin⟩
  exact hmar.close hb hf g.null g.live hk hM hcover

end Cerny.Model

