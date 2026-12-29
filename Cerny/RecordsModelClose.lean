module

public import Cerny.RecordsModelTrim
public import Cerny.RecordsModelCost
public import Cerny.RecordsModelLift
public import Cerny.RecordsModelPrepared

/-! # Contradiction in a dispersed chart for the finite linear observation theorem -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module Filter

universe u

variable {n d m J K M r t H : ℕ} {C α π X β : ℝ}

variable {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a D : List ι} {L R : Draw ι} {W : Submodule ℚ (Fin n → ℚ)}

theorem Margins.close (g : Margins n d K r C α (threshold K) X)
    (hb : Bound.{u}) (f : Frame A Y a W L R H d C α (1/X^20))
    (hw : W ≤ Four.null ℚ A Y D) (hd : α*n ≤ (A.act Y D).card) (hk : 8 ≤ α*K)
    (hM : (M:ℝ) ≤ 2*finrank ℚ W*X)
    (hcover : 16*(n:ℝ)^3*(1-1/(2*C*finrank ℚ W))^M < 1) : False := by
  obtain ⟨Z,V,h⟩ := f.tuple hw hd g.dsmall hk
  obtain ⟨J,hl,hu⟩ := g.columns
  have hn := g.nbig
  have hx := g.xpos
  have hs : (d:ℝ) ≤ α/2*n := by
    linarith only [g.dsmall,(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hy := hb f h M J r (1/X^10) (1/X^6) (1/X^3) hn hs g.csmall hcover
    (by positivity) (g.changes hu) (g.tolerance hu) (by positivity) g.residual.1 g.residual.2
  have ht : 0 < (finrank ℚ W : ℝ) := Nat.cast_pos.mpr f.active
  have h₁ := g.cap_cost (finrank ℚ W)
  have h₂ := g.training_cost hl hM
  have h₃ := g.sample_cost f.dense hM
  linarith only [ht,hy,h₁,h₂,h₃]

end Cerny.Model

