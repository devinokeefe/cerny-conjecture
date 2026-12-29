module

public import Cerny.ThreeMarkerPresent

/-!
# First tree (6). Two-stage binary markers

The head stage takes the union of child tests. In the tail stage a
positive test also requires a singleton at the current node. Thus the
test witnesses a path with singleton counts for the whole second
stage. Its alphabet and underlying words are fixed before v is chosen.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

universe u

structure Code (ι : Type u) where
  words : Finset (List ι)
  check : (List ι → Prop) → Prop
  congr : ∀ {p q : List ι → Prop}, (∀ w ∈ words, p w ↔ q w) → (check p ↔ check q)
  stable : ∀ {p : List ι → Prop} {b : Prop}, (∀ w ∈ words, p w ↔ b) → (check p ↔ b)

namespace Code

variable {ι Ω : Type*} [Fintype Ω] [Nonempty Ω] {n : ℕ}
    {A : DFA ι (Fin n)} {Y : Finset (Fin n)} {v w : List ι}

def point (w : List ι) : Code ι where
  words := {w}
  check := fun p => p w
  congr h := h w (mem_singleton_self w)
  stable h := h w (mem_singleton_self w)

def join (head : Bool) (w : List ι) (C : Ω → Code ι) : Code ι where
  words := insert w (univ.biUnion fun i => (C i).words)
  check p := (head = false → p w) ∧ ∃ i, (C i).check p
  congr h := by
    refine and_congr (imp_congr_right fun _ => h w (mem_insert_self ..)) (exists_congr ?_)
    intro i
    apply (C i).congr
    exact fun v hv => h v (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩))
  stable h := by
    have he (i : Ω) := (C i).stable (fun v hv =>
      h v (mem_insert_of_mem (mem_biUnion.mpr ⟨i,mem_univ _,hv⟩)))
    constructor
    · rintro ⟨_,i,hi⟩
      exact (he i).mp hi
    intro hb
    obtain ⟨i⟩ := ‹Nonempty Ω›
    exact ⟨fun _ => (h w (mem_insert_self ..)).mpr hb,i,(he i).mpr hb⟩

def mark (C : Code ι) (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι) (x : Fin n) :=
  C.check fun w => oneAt A Y (w++v) x

theorem mem_join {head : Bool} {C : Ω → Code ι} {v w : List ι} :
    v ∈ (join head w C).words ↔ v = w ∨ ∃ i, v ∈ (C i).words := by
  simp only [join, mem_insert, mem_biUnion, mem_univ, true_and]

theorem join_card {J k : ℕ} {C : Ω → Code ι} (head : Bool) (w : List ι)
    (hj : Fintype.card Ω ≤ J) (hs : ∀ i, (C i).words.card ≤ (J+1)^k) :
    (join head w C).words.card ≤ (J+1)^(k+1) := by
  refine (card_insert_le _ _).trans ?_
  rw [pow_succ', add_mul, one_mul]
  have hu := card_biUnion_le_card_mul (univ : Finset Ω) (fun i => (C i).words)
    ((J+1)^k) (fun i _ => hs i)
  rw [card_univ] at hu
  exact Nat.add_le_add (hu.trans (Nat.mul_le_mul_right _ hj)) (show 0 < (J+1)^k by positivity)

theorem join_mark {head : Bool} {C : Ω → Code ι} {x : Fin n} :
    (join head w C).mark A Y v x ↔
      (head = false → oneAt A Y (w++v) x) ∧ ∃ i, (C i).mark A Y v x :=
  Iff.rfl

end Code

end Cerny.Triple
