module

public import Cerny.ThreeMarkerNode

/-!
# First tree (4)–(9). Finite construction of the two-stage marker

Both halves have J levels. Unresolved irregular requests shrink along
every child, and the counter is restarted separately at every midpoint.
Each level contributes at most a factor J+1 to the number of words.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Finset Stat
open scoped Classical

variable {n K B J s : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y Z B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h w : List ι}
    {I : Finset (Finset (Fin n))} {m : Code ι} {head : Bool}

structure Bounds (A : DFA ι (Fin n)) (Y Z : Finset (Fin n))
    (B J s : ℕ) (w : List ι) (m : Code ι) : Prop where
  size : m.words.card ≤ (J+1)^s
  length : ∀ v ∈ m.words, v.length ≤ w.length + s*B
  image : ∀ v ∈ m.words, A.act Y v ⊆ Z

theorem initial (hw : A.act Y w ⊆ Z) : Bounds A Y Z B J 0 w (Code.point w) := by
  refine ⟨by simp [Code.point],?_,?_⟩
  · intro v hv
    have h : v = w := mem_singleton.mp hv
    simp [h]
  · intro v hv
    exact mem_singleton.mp hv ▸ hw

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
include a

theorem prepend_image (hw : A.act Y w ⊆ Z) (i : G.Ω) : A.act Y (G.word i++w) ⊆ Z := by
  rw [A.act_append]
  exact (A.act_mono (a.returns i) _).trans hw

theorem Bounds.join (head : Bool) (hw : A.act Y w ⊆ Z)
    (F : Finset G.Ω) [Nonempty ↥F] (hf : F.card ≤ J) (m : ↥F → Code ι)
    (hm : ∀ i : ↥F, Bounds A Y Z B J s (G.word i.val++w) (m i)) :
    Bounds A Y Z B J (s+1) w (Code.join head w m) := by
  refine ⟨Code.join_card head w (by simpa using hf) (fun i => (hm i).size), ?_, ?_⟩
  · intro v hv
    rcases Code.mem_join.mp hv with rfl | ⟨i,hi⟩
    · exact Nat.le_add_right _ _
    apply ((hm i).length v hi).trans
    rw [List.length_append, Nat.succ_mul]
    have := a.room i.val
    omega
  intro v hv
  rcases Code.mem_join.mp hv with rfl | ⟨i,hi⟩
  · exact hw
  exact (hm i).image v hi

theorem extend (he : 0 ≤ e) (hj : 0 < J)
    (hs : (5*e)^J * (candidates n K).card < 1)
    (hstart : ∀ u, A.act Y u ⊆ Z → ∃ c : Code ι,
      Bounds A Y Z B J s u c ∧ Ensures head A Y B₀ ρ K Z ∅ u c)
    (l : ℕ) (hw : A.act Y w ⊆ Z)
    (hb : (5*e)^l * I.card < 1) :
    ∃ c : Code ι, Bounds A Y Z B J (s+l) w c ∧ Ensures head A Y B₀ ρ K Z I w c := by
  induction l generalizing I w with
  | zero =>
    rw [pow_zero,one_mul] at hb
    have hi : I.card < 1 := by exact_mod_cast hb
    have hz : I = ∅ := card_eq_zero.mp (by omega)
    rw [hz]
    exact hstart w hw
  | succ l ih =>
    obtain ⟨F,hf,hne,hl,hg⟩ := children a he hj hs I w
    let _ : Nonempty ↥F := hne.to_subtype
    rw [pow_succ, mul_assoc] at hb
    have hhh (i : ↥F) := ih (I := Menu.left I (pending A Y B₀ ρ G w) i.val)
      (prepend_image a hw i.val)
      ((mul_le_mul_of_nonneg_left (hl i.val i.property) (by positivity)).trans_lt hb)
    choose m hm hpass using hhh
    exact ⟨Code.join head w m, Bounds.join a head hw F hf m hm,
      combine a hw F hg m hpass⟩

theorem construct (he : 0 ≤ e) (hj : 0 < J)
    (hs : (5*e)^J * (candidates n K).card < 1) :
    ∃ m : Code ι, Bounds A Y Z B J (J+J) h m ∧
      Ensures true A Y B₀ ρ K Z (candidates n K) h m := by
  have tail (w : List ι) (hw : A.act Y w ⊆ Z) :=
    extend a (s := 0) (head := false) he hj hs
      (fun u hu => ⟨Code.point u, initial hu, leaf a hu rfl⟩) J hw hs
  apply extend a (s := J) he hj hs _ J a.image hs
  intro u hu
  obtain ⟨m,hb,hc⟩ := tail u hu
  rw [zero_add] at hb
  exact ⟨m,hb,restart hc rfl⟩

end Cerny.Triple.Tree
