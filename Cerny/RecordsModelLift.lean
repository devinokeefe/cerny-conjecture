module

public import Cerny.RecordsModelSuccess
public import Cerny.RecordsModelRank
public import Cerny.RecordsModelTuple

/-! # One subspace per suffix for every successful readout -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

theorem Frame.common (f : Frame A Y a W L R H d C α ε)
    (Z : Finset (Fin n)) (hp : 0 < π) (j : R.Ω) :
    ∃ V ≤ W, (finrank ℚ W : ℝ) ≤ finrank ℚ V + (3*C*finrank ℚ W*d/n)/(π/4) ∧
      ∀ h : List ι, π/4 ≤ test A Y Z a W L R h j →
        ∀ b ∈ V, ∑ x∈Z, b (A.evalFrom x (h ++ (R.word j ++ a))) = 0 := by
  let I := {h : List ι // π/4 ≤ test A Y Z a W L R h j}
  let v := fun i => L.word i ++ (R.word j ++ a)
  let U := fun i => W.map (push ℚ A (v i))
  let F := fun h : I => equation A Z (h.val ++ (R.word j ++ a))
  have he (i : L.Ω) : U i ≤ W := by
    rintro _ ⟨b,hb,rfl⟩
    have hs := f.stable (L.word i ++ R.word j) b hb
    rwa [List.append_assoc] at hs
  have hc (i : L.Ω) : (finrank ℚ W:ℝ) ≤ finrank ℚ (U i) + 3*C*finrank ℚ W*d/n :=
    f.pushed_rank (w:=v i) (by
      have hv := f.room i j
      simp only [v,List.length_append]
      omega)
  have hg (h : I) : π/4 ≤ L.law.prob (fun i => ∀ b∈U i, F h b = 0) := by
    apply le_trans h.property
    apply L.law.prob_mono
    rintro i hi _ ⟨b,hb,rfl⟩
    exact (observed_iff f.base).mp hi b hb
  obtain ⟨V,hv,hc',hall⟩ := common_codim W L.law U F he hc (by positivity) hg
  exact ⟨V,hv,hc',fun h hh => hall ⟨h,hh⟩⟩

theorem Frame.lift (f : Frame A Y a W L R H d C α ε)
    (g : Lift A Y W L Z K π) (hp : 0 < π) :
    ∃ V, Tuple A a R W V Z K ((3*C*finrank ℚ W*d/n)/(π/4))
      ((ε + K*(3*ε+3*d/Y.card))/(π/4)) := by
  choose V hv hc hall using f.common Z hp
  refine ⟨V,g.positive,g.bounded,hv,hc,?_⟩
  intro h hh
  apply le_trans _ (f.fail g hp hh)
  exact R.law.prob_mono fun j hn htest => hn (hall j h htest)

def threshold (K : ℕ) : ℝ := 1/(2*2^K)/4

theorem threshold_pos (K : ℕ) : 0 < threshold K := by unfold threshold; positivity

theorem Frame.tuple (f : Frame A Y a W L R H d C α ε)
    (hw : W ≤ Four.null ℚ A Y D) (hd : α*n ≤ (A.act Y D).card)
    (hs : 8*(d:ℝ) ≤ α*n) (hk : 8 ≤ α*K) :
    ∃ Z V, Tuple A a R W V Z K ((3*C*finrank ℚ W*d/n)/threshold K)
      ((ε + K*(3*ε+3*d/Y.card))/threshold K) := by
  obtain ⟨Z,hg⟩ := tuple_selection f hw hd hs hk
  exact ⟨Z,f.lift hg (by positivity)⟩

end Cerny.Model

