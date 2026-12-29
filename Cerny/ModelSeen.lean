module

public import Cerny.ModelFit
public import Cerny.PhaseModelCover

/-!
# Common linear model (56). Reaching a retained origin

The witness of visibility is independent of the later physical sample.
Only the displayed array is used to delete origins before transferring
the omission estimate by the insertion law.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n J H d : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y : Finset (Fin n)} {a : List ι} {L R : Draw ι}
    {W : Submodule ℚ (Fin n → ℚ)} {C α ε e : ℝ}

def Seen (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (W : Submodule ℚ (Fin n → ℚ)) (L R : Draw ι) (C e : ℝ)
    (x : Fin n) (v : Fin J → R.Ω) : Prop :=
  ∃ h : List ι, h.length ≤ n ∧ ∃ i,
    x ∈ A.act (Model.displaySet W Y C e (fun j => run A Y a L R h i (v j))) (L.word i ++ h)

theorem Frame.unseen (f : Frame A Y a W L R H d C α ε)
    (hd : (d:ℝ) ≤ α/2*n) (he0 : 0 ≤ e)
    (he : (2*(J:ℝ)+(J+1:ℝ)*(2*J+1))*d ≤ e*n) (x : Fin n) :
    (R.law.powers J).prob (fun v => ¬Seen A Y a W L R C e x v) ≤
      4/α*(4*e/α+J*ε) := by
  have hm (i) : α/2*n ≤ (A.act Y (L.word i)).card := by
    obtain ⟨j⟩ := R.law.exists_sample
    have hr := f.room i j
    have hh : Y.card ≤ (A.act Y (L.word i)).card + d :=
      by have ht := f.loss (L.word i) (by omega)
         omega
    have hu := (Nat.cast_le (α:=ℝ)).mpr hh
    rw [Nat.cast_add] at hu
    linarith only [f.dense,hd,hu]
  obtain ⟨h,hh,hb⟩ := Insertion.cover f.insert f.connected J (Model.displaySet W Y C e)
    f.positive f.dense hm he0 (fun i v u hu => (f.displaySet he i v u hu).omitted) x
  exact le_trans ((R.law.powers J).prob_mono (fun v hn hh' => hn ⟨h,hh,hh'⟩)) hb

theorem Frame.seen_fit [NeZero n] (f : Frame A Y a W L R H d C α ε)
    (he : (2*((J:ℝ)+1)+(J+2:ℝ)*(2*((J:ℝ)+1)+1))*d ≤ e*n)
    {x : Fin n} {v : Fin (J+1) → R.Ω} (hx : Seen A Y a W L R C e x v) (M : ℕ) :
    (sampling n M).prob (fun z =>
      ¬ Fits A W (univ.image z) (fun k => R.word (v k) ++ a) x) ≤ rate C W M := by
  obtain ⟨h,hh,i,hi⟩ := hx
  have he' : (2*((J+1:ℕ):ℝ)+(((J+1:ℕ):ℝ)+1)*(2*((J+1:ℕ):ℝ)+1))*d ≤ e*n := by
    push_cast
    convert he using 1
    ring
  have ht := f.displaySet he' i v h hh
  refine f.fit (e:=e) ?_ hi
  simpa only [run,List.append_assoc] using ht

end Cerny.Model
