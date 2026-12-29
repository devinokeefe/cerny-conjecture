module

public import Cerny.PhaseModelLabel
public import Cerny.PhaseModelRepeated
public import Cerny.RecordsLength

/-! # Model (56). A witness for every fixed query in a common sample -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}

variable {e α : ℝ} {J : ℕ}
    {I : (Fin J → (↥Y → Fin n)) → Finset (Fin n)}

def retained (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (L R : Draw ι) (I : (Fin J → (↥Y → Fin n)) → Finset (Fin n))
    (h : List ι) (i : L.Ω) (v : Fin J → R.Ω) :=
  I (fun j => run A Y a L R h i (v j))

theorem initial
    (hα : 0 < α) (hm : ∀ i, α/2*n ≤ (A.act Y (L.word i)).card)
    (he : 0 ≤ e)
    (hl : ∀ (i : L.Ω) (v : Fin J → R.Ω),
      ((Y \ retained A Y a L R I [] i v).card:ℝ) ≤ e*n) :
    ∃ z, α/4 ≤ L.law.prob (fun i => z ∈ A.act Y (L.word i)) ∧
      L.law.mean (fun i => (R.law.powers J).prob fun v =>
        z ∈ A.act (Y \ retained A Y a L R I [] i v) (L.word i)) ≤ 4*e/α := by
  have hn : 0 < (n:ℝ) := Nat.cast_pos.mpr (Fin.pos A.start)
  refine choose_label _ _ hn hα he (fun _ => L.law.prob_le_one _)
    (fun _ => L.law.mean_nonneg (fun _ => (R.law.powers J).prob_nonneg _)) ?_ ?_
  · unfold FiniteLaw.prob
    rw [← L.law.mean_sum univ (fun x i => flag (x ∈ A.act Y (L.word i)))]
    exact L.law.le_mean fun i => (hm i).trans_eq (flag_sum _).symm
  let B := fun i v => A.act (Y \ retained A Y a L R I [] i v) (L.word i)
  rw [← L.law.mean_sum univ (fun x i => (R.law.powers J).prob (fun v => x ∈ B i v))]
  apply L.law.mean_le
  intro i
  unfold FiniteLaw.prob
  rw [← (R.law.powers J).mean_sum univ (fun x v => flag (x ∈ B i v))]
  apply (R.law.powers J).mean_le
  intro v
  rw [flag_sum]
  exact (Nat.cast_le.mpr (A.card_act_le _ _)).trans (hl i v)

theorem witness_mean {x z : Fin n}
    (hp : α/4 ≤ L.law.prob (fun i => z ∈ A.act Y (L.word i)))
    (hh : A.evalFrom z h = x) :
    (R.law.powers J).prob (fun v => ¬∃ i,
      x ∈ A.act (retained A Y a L R I h i v) (L.word i ++ h)) * (α/4) ≤
      L.law.mean (fun i => (R.law.powers J).prob fun v =>
        z ∈ A.act (Y \ retained A Y a L R I h i v) (L.word i)) := by
  let T := fun i v => retained A Y a L R I h i v
  unfold FiniteLaw.prob
  rw [← FiniteLaw.mean_mul,L.law.mean_comm (R.law.powers J)
    (fun i v => flag (z ∈ A.act (Y \ T i v) (L.word i)))]
  apply (R.law.powers J).mean_mono
  intro v
  by_cases he : ∃ i, x ∈ A.act (T i v) (L.word i ++ h)
  · rw [flag_of_false (not_not.mpr he),zero_mul]
    exact L.law.mean_nonneg fun _ => flag_nonneg _
  rw [flag_of_true he,one_mul]
  refine hp.trans (L.law.prob_mono ?_)
  intro i hi
  obtain ⟨t,ht,hz⟩ := A.mem_act.mp hi
  refine A.mem_act.mpr ⟨t,mem_sdiff.mpr ⟨ht,?_⟩,hz⟩
  intro h'
  exact he ⟨i,A.mem_act.mpr ⟨t,h',by rw [DFA.evalFrom_of_append,hz,hh]⟩⟩

theorem Insertion.cover : CoverBound.{u} := by
  intro n ι A Y a L R ε α e hi hc J I hα _hy hm he hl x
  obtain ⟨z,hp,hb⟩ := initial (a:=a) (I:=I) (R:=R) hα hm he
    (fun i v => hl i v [] (Nat.zero_le _))
  obtain ⟨h,hh,hlen⟩ := A.exists_short_route (hc z x)
  rw [Fintype.card_fin] at hlen
  refine ⟨h,by omega,?_⟩
  have hu := hi.repeated J
    (fun i v => flag (z ∈ A.act (Y \ I v) (L.word i)))
    (fun _ _ => by rw [abs_of_nonneg (flag_nonneg _)]; exact flag_le_one _) h (by omega)
  have ha := (witness_mean (R:=R) (I:=I) (a:=a) hp hh).trans
    (hu.trans (add_le_add hb le_rfl))
  rw [div_mul_eq_mul_div,le_div_iff₀ hα]
  unfold retained at ha
  linarith only [ha]

end Cerny.Model
