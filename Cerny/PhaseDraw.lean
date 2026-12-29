module

public import Cerny.RecordsCounts

/-!
# S2. Independent finite draws of physical words

A draw carries its own finite sample space. Concatenation uses the
product law. This keeps the sample coordinates available for the rank
product and permits repeated physical words in the support.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat

universe u v

structure Draw (ι : Type u) where
  Ω : Type
  finite : Fintype Ω
  law : @FiniteLaw Ω finite
  word : Ω → List ι

attribute [instance] Draw.finite

namespace Draw

variable {ι : Type u} {σ : Type v} [DecidableEq σ]

def pure (w : List ι) : Draw ι where
  Ω := Unit
  finite := inferInstance
  law := FiniteLaw.point ()
  word := fun _ => w

def append (X Y : Draw ι) : Draw ι where
  Ω := X.Ω × Y.Ω
  finite := inferInstance
  law := X.law.prod Y.law
  word := fun s => X.word s.1 ++ Y.word s.2

def mean (X : Draw ι) (f : List ι → ℝ) : ℝ := X.law.mean fun i => f (X.word i)

@[simp] theorem mean_pure (w : List ι) (f : List ι → ℝ) : (pure w).mean f = f w := by
  exact (FiniteLaw.point ()).mean_const _

theorem mean_append (X Y : Draw ι) (f : List ι → ℝ) :
    (X.append Y).mean f = X.mean (fun v => Y.mean (fun w => f (v ++ w))) := by
  exact X.law.mean_prod Y.law (fun s => f (X.word s.1 ++ Y.word s.2))

theorem mean_mono (X : Draw ι) {f g : List ι → ℝ} (h : ∀ v, f v ≤ g v) :
    X.mean f ≤ X.mean g := X.law.mean_mono (fun i => h (X.word i))

@[simp] theorem mean_const (X : Draw ι) (r : ℝ) : X.mean (fun _ => r) = r := X.law.mean_const r

theorem mean_add (X : Draw ι) (f g : List ι → ℝ) :
    X.mean (fun v => f v + g v) = X.mean f + X.mean g :=
  X.law.mean_add _ _

theorem mean_sub (X : Draw ι) (f g : List ι → ℝ) :
    X.mean (fun v => f v - g v) = X.mean f - X.mean g :=
  X.law.mean_sub _ _

theorem mean_comm (X Y : Draw ι) (f : List ι → List ι → ℝ) :
    X.mean (fun v => Y.mean (fun w => f v w)) =
      Y.mean (fun w => X.mean (fun v => f v w)) :=
  X.law.mean_comm Y.law (fun i j => f (X.word i) (Y.word j))

def imageRank (X : Draw ι) (A : DFA ι σ) (R : Finset σ) : ℝ :=
  X.mean fun v => (A.act R v).card

def Returns (X : Draw ι) (A : DFA ι σ) (R : Finset σ) : Prop :=
  ∀ i, A.act R (X.word i) ⊆ R

theorem Returns.append {X Y : Draw ι} {A : DFA ι σ} {R : Finset σ}
    (hx : X.Returns A R) (hy : Y.Returns A R) : (X.append Y).Returns A R := by
  rintro ⟨i, j⟩
  change A.act R (X.word i ++ Y.word j) ⊆ R
  rw [DFA.act_append]
  exact (A.act_mono (hx i) _).trans (hy j)

theorem imageRank_ge (X : Draw ι) (A : DFA ι σ) {R : Finset σ} (hr : R.Nonempty) :
    1 ≤ X.imageRank A R := by
  apply X.law.le_mean
  intro i
  change 1 ≤ ((A.act R (X.word i)).card : ℝ)
  exact_mod_cast (show 1 ≤ (A.act R (X.word i)).card from
    Finset.card_pos.mpr (hr.image _))

theorem imageRank_le (X : Draw ι) (A : DFA ι σ) (R : Finset σ) :
    X.imageRank A R ≤ R.card :=
  X.law.mean_le (fun _ => Nat.cast_le.mpr (A.card_act_le _ _))

theorem append_le_left (X Y : Draw ι) (A : DFA ι σ) (R : Finset σ) :
    (X.append Y).imageRank A R ≤ X.imageRank A R := by
  unfold imageRank
  rw [mean_append]
  apply X.mean_mono
  intro v
  apply Y.law.mean_le
  intro j
  simp only [DFA.act_append]
  exact Nat.cast_le.mpr (A.card_act_le _ _)

theorem Returns.append_le_right {X : Draw ι} {A : DFA ι σ} {R : Finset σ}
    (hx : X.Returns A R) (Y : Draw ι) :
    (X.append Y).imageRank A R ≤ Y.imageRank A R := by
  unfold imageRank
  rw [mean_append]
  apply X.law.mean_le
  intro i
  apply Y.mean_mono
  intro v
  rw [DFA.act_append]
  exact Nat.cast_le.mpr (Finset.card_le_card (A.act_mono (hx i) _))

end Draw

end Cerny.Stat
