module

public import Cerny.PhaseSchedule

/-!
# B.4. Installing the sampled maps in a board

At slot i the alternatives are maps f and ρ f. Every command consists of
a menu prefix, the representative of the selected map and a menu suffix.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset Sampling

variable {m : ℕ} {T α Q : Type*} {A : DFA α Q} {F : Finset (Q → Q)}

structure Trial (A : DFA α Q) (T : Type*) (F : Finset (Q → Q)) where
  R : Finset Q
  p : Q
  ρ : Equiv.Perm F
  pre : T → List α
  post : T → List α
  rep : F → List α
  acts : ∀ x : F, ∀ y, A.evalFrom y (rep x) = x.val y

namespace Trial

variable (G : Trial A T F)

def pick (x : F) (c : Bool) : F := if c then G.ρ x else x

def commands (s : Fin m → F) : Commands m T α :=
  fun i d c => (G.pre d ++ G.rep (G.pick (s i) c)) ++ G.post d

def board (s : Fin m → F) : Board m T α Q :=
  ⟨A, G.commands s, G.R, G.p⟩

lemma interval {s t : Fin m → F} {p q : Pattern m T} {a b : ℕ}
    (h : ∀ l : Fin m, a ≤ l.val → l.val < b → s l = t l ∧ p l = q l) :
    block (G.commands s) p a b = block (G.commands t) q a b := by
  apply block_congr
  intro l ha hb
  simp only [entry, commands, (h l ha hb).1, (h l ha hb).2]

/-- B.4.38. After fixing all other samples and choices, both exterior
words are fixed, even when the tested column depends on the suffix. -/
theorem split_slot (u : List α) (p : Pattern m T) (i : Fin m) (d : T)
    (s : F → Fin m → F) (x₀ : F) (hi : ∀ x, s x i = x)
    (ho : ∀ x y l, l ≠ i → s x l = s y l) :
    ∃ a b : List α, ∀ x c,
      run (G.commands (s x)) (put p i d c) ++ u =
        (a ++ G.rep (G.pick x c)) ++ b := by
  refine ⟨block (G.commands (s x₀)) p 0 i.val ++ G.pre d,
    G.post d ++ block (G.commands (s x₀)) p (i.val+1) m ++ u, ?_⟩
  intro x c
  have h₁ : block (G.commands (s x)) p 0 i.val =
      block (G.commands (s x₀)) p 0 i.val :=
    G.interval fun l _ hl => ⟨ho x x₀ l (by omega), rfl⟩
  have h₂ : block (G.commands (s x)) p (i.val+1) m =
      block (G.commands (s x₀)) p (i.val+1) m :=
    G.interval fun l hl _ => ⟨ho x x₀ l (by omega), rfl⟩
  rw [run_put, h₁, h₂]
  simp only [commands, hi, List.append_assoc]

variable [DecidableEq Q]

def observe (u : List α) (J : (Fin m → F) → Pattern m T → Q → ℝ)
    (s : Fin m → F) (p : Pattern m T) : ℝ :=
  ∑ y ∈ A.act G.R (run (G.commands s) p ++ u), J s p y

def Secure (m : ℕ) (u : List α) : Prop :=
  ∀ s : Fin m → F, ∀ p, A.Protected G.R (run (G.commands s) p ++ u).length

lemma image_split (a b : List α) (x : F) :
    A.act G.R ((a ++ G.rep x) ++ b) =
      (A.act G.R a).image ((fun y => A.evalFrom y b) ∘ x.val) := by
  rw [List.append_assoc, DFA.act_append]
  simp only [DFA.act, DFA.evalFrom_of_append, G.acts, Function.comp_def]

lemma inj_split {a b : List α} {x : F}
    (hp : A.Protected G.R ((a ++ G.rep x) ++ b).length) :
    Set.InjOn ((fun y => A.evalFrom y b) ∘ x.val) (A.act G.R a) := by
  rw [List.append_assoc, List.length_append] at hp
  have ht := (hp.transport (v := a) (M := (G.rep x ++ b).length) le_rfl) _ le_rfl
  simpa only [Function.comp_def, DFA.evalFrom_of_append, G.acts] using ht

def SuffixOnly (r : ℕ) (J : (Fin m → F) → Pattern m T → Q → ℝ) : Prop :=
  ∀ s t p q, (∀ l : Fin m, r ≤ l.val → s l = t l ∧ p l = q l) →
    J s p = J t q

variable [Fintype Q]

theorem varies [Nonempty F] {u : List α} (h : G.Secure m u)
    {r : ℕ} {J : (Fin m → F) → Pattern m T → Q → ℝ}
    {D : ℝ} (hj : SuffixOnly r J) (he : ∀ s p, ∑ y, J s p y ^ 2 ≤ D)
    (i : Fin m) (hi : i.val < r) (p : Pattern m T) (d : T) :
    Varies G.ρ i D (fun s => G.observe u J s (put p i d false))
      (fun s => G.observe u J s (put p i d true)) := by
  intro s hs ho
  obtain ⟨x₀⟩ := ‹Nonempty F›
  obtain ⟨a, b, hw⟩ := G.split_slot u p i d s x₀ hs ho
  refine ⟨A.act G.R a, fun y => A.evalFrom y b, J (s x₀) p, ?_, he _ _, ?_⟩
  · intro f hf
    let x : F := ⟨f, hf⟩
    have hp := h (s x) (put p i d false)
    rw [hw, pick] at hp
    exact G.inj_split (x := x) hp
  · have hfix (x : F) (c : Bool) : J (s x) (put p i d c) = J (s x₀) p :=
      hj _ _ _ _ fun l hl =>
        ⟨ho x x₀ l (by omega), put_other _ _ _ _ (by omega)⟩
    intro x
    constructor <;> simp only [observe, hw, G.image_split, hfix, pick] <;> rfl

end Trial

end Cerny.Phase.Game
