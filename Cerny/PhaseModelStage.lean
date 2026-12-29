module

public import Cerny.PhaseModelInput
public import Cerny.PhaseModelGame

/-! # Simultaneous conditional entropy optimizers for a prescribed length split -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Finset
open scoped Classical

universe u

variable {n H s : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y : Finset (Fin n)}
    {a v w h : List ι} {L R : Draw ι} {ε δ : ℝ}


variable {b c : ℕ}

def payoff (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι)
    (L R : Draw ι) : ℝ :=
  game (run A Y a L R []) L.law R.law

structure Stage (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι) (b c : ℕ) where
  left : Draw ι
  right : Draw ι
  lenL : ∀ i, (left.word i).length ≤ b
  lenR : ∀ j, (right.word j).length ≤ c
  minL : ∀ L : Draw ι, (∀ i, (L.word i).length ≤ b) →
    payoff A Y a left right ≤ payoff A Y a L right
  maxR : ∀ R : Draw ι, (∀ j, (R.word j).length ≤ c) →
    payoff A Y a left R ≤ payoff A Y a left right

theorem stage (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (a : List ι) (b c : ℕ) :
    Nonempty (Stage A Y a b c) := by
  have : Nonempty ↥(A.shortMaps b) := (A.shortMaps_nonempty b).to_subtype
  have : Nonempty ↥(A.shortMaps c) := (A.shortMaps_nonempty c).to_subtype
  have hw (B : ℕ) (i : ↥(A.shortMaps B)) :=
    A.mem_shortMaps.mp i.property
  choose w len eval using hw
  let O := fun (i : ↥(A.shortMaps b)) (j : ↥(A.shortMaps c)) =>
    obs A Y (w b i ++ (w c j ++ a))
  obtain ⟨p,q,hs⟩ := game_saddle O
  let L : Draw ι := ⟨_,inferInstance,p,w b⟩
  let R : Draw ι := ⟨_,inferInstance,q,w c⟩
  refine ⟨⟨L,R,len b,len c,?_,?_⟩⟩
  · intro X hX
    let f : X.Ω → ↥(A.shortMaps b) := fun i =>
      ⟨_,A.mem_shortMaps.mpr ⟨X.word i,hX i,rfl⟩⟩
    have h := hs (X.law.transport f) q
    rw [game_transport_left] at h
    have he : (fun i j => O (f i) j) = run A Y a X R [] := by
      funext i j x
      simp only [O,run,obs,List.nil_append,DFA.evalFrom_of_append]
      rw [congrFun (eval b (f i)) x.val]
    rw [he] at h
    exact h
  · intro X hX
    let f : X.Ω → ↥(A.shortMaps c) := fun j =>
      ⟨_,A.mem_shortMaps.mpr ⟨X.word j,hX j,rfl⟩⟩
    have h := hs p (X.law.transport f)
    rw [game_transport_right] at h
    have he : (fun i j => O i (f j)) = run A Y a L X [] := by
      funext i j x
      simp only [O,run,obs,List.nil_append,DFA.evalFrom_of_append]
      rw [congrFun (eval c (f j)) (A.evalFrom x.val (w b i))]
    rw [he] at h
    exact h

private lemma entropy_count {I : Type} [Fintype I] (p : FiniteLaw I)
    (W : I → List ι) (hW : ∀ i, (W i).length ≤ H) :
    (p.transport (fun i => obs A Y (W i ++ a))).entropy ≤
      Real.log (count A Y a H) := by
  unfold count
  refine FiniteLaw.entropy_le_log_card _ _ ((A.shortMaps_nonempty H).image _) ?_
  intro f hf
  by_contra hn
  have hne (i : I) : obs A Y (W i ++ a) ≠ f := by
    intro he
    exact hn (mem_image.mpr ⟨_,A.mem_shortMaps.mpr ⟨W i,hW i,rfl⟩,by
      rw [← he]
      funext x
      simp [obs,DFA.evalFrom_of_append]⟩)
  simp only [FiniteLaw.wt_transport, flag_of_false (hne _),
    FiniteLaw.mean_const, lt_self_iff_false] at hf

theorem Stage.bound (t : Stage A Y a b c) (hb : b + c ≤ H) :
    |payoff A Y a t.left t.right| ≤ Real.log (count A Y a H) := by
  have hw (i : t.left.Ω) (j : t.right.Ω) :
      (t.left.word i ++ t.right.word j).length ≤ H := by
    rw [List.length_append]
    exact (Nat.add_le_add (t.lenL i) (t.lenR j)).trans hb
  rw [payoff, game, abs_sub_le_iff]
  constructor
  · apply sub_le_self _ (t.right.law.mean_nonneg fun _ =>
      FiniteLaw.entropy_nonneg _) |>.trans
    apply t.left.law.mean_le
    intro i
    simpa only [List.append_assoc] using!
      entropy_count (A:=A) (Y:=Y) (a:=a) t.right.law
        (fun j => t.left.word i ++ t.right.word j) (hw i)
  · apply sub_le_self _ (t.left.law.mean_nonneg fun _ =>
      FiniteLaw.entropy_nonneg _) |>.trans
    apply t.right.law.mean_le
    intro j
    simpa only [run, List.nil_append, List.append_assoc] using
      entropy_count (A:=A) (Y:=Y) (a:=a) t.left.law
        (fun i => t.left.word i ++ t.right.word j) (fun i => hw i j)

end Cerny.Model
