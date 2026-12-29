module

public import Cerny.PhaseFinite
public import Cerny.SelectorTest

/-!
# B.4. Instantiating a board from an occupancy menu

The suffix b is common to every nonblank command. The available protection
and privacy horizons appear separately, and each cost counts actual letters.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {F : Finset (Q → Q)} {m H L j W Z : ℕ} {w d b : List α} {p : Q}

abbrev Buttons (M : A.HitMenu b p) := ↥M.T × ↥M.S

lemma card_buttons (M : A.HitMenu b p) : Fintype.card (Buttons M) ≤ Fintype.card Q ^ 3 := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, pow_succ]
  exact Nat.mul_le_mul M.cardT M.cardS

def install (M : A.HitMenu b p) (w : List α) (ρ : Equiv.Perm F)
    (v : F → List α) (hv : ∀ x : F, ∀ y, A.evalFrom y (v x) = x.val y) :
    Trial A (Buttons M) F where
  R := A.fullImage w
  p := p
  ρ := ρ
  pre := fun d => d.1.val
  post := fun d => d.2.val ++ b
  rep := v
  acts := hv

lemma install_command (M : A.HitMenu b p) (w : List α) (ρ : Equiv.Perm F)
    (v : F → List α) (hv : ∀ x : F, ∀ y, A.evalFrom y (v x) = x.val y)
    (s : Fin m → F) (i : Fin m) (a : Buttons M) (c : Bool) :
    (install M w ρ v hv).commands s i a c =
      ((a.1.val ++ v (if c then ρ (s i) else s i)) ++ a.2.val) ++ b := by
  simp only [install, Trial.commands, Trial.pick, List.append_assoc]

lemma install_ends (M : A.HitMenu b p) (w : List α) (ρ : Equiv.Perm F)
    (v : F → List α) (hv : ∀ x : F, ∀ y, A.evalFrom y (v x) = x.val y)
    (s : Fin m → F) (i : Fin m) (a : Buttons M) (c : Bool) :
    A.fullImage ((install M w ρ v hv).commands s i a c) ⊆ A.fullImage b := by
  rw [install_command]
  exact A.fullImage_append_subset _ _

lemma install_rules (M : A.HitMenu b p) (ρ : Equiv.Perm F)
    (hρ : ∀ x, ρ x ≠ x) (v : F → List α)
    (hv : ∀ x : F, ∀ y, A.evalFrom y (v x) = x.val y)
    (hL : ∀ x, 2 * Fintype.card Q + (v x).length + b.length ≤ L)
    (hj : j < A.rank w)
    (hR : A.Protected (A.fullImage w) (H + m * L))
    (hp : A.Private (A.fullImage b) p (H + m * L))
    (s : Fin m → F) :
    Rules ((install M w ρ v hv).board s) H L j := by
  refine ⟨hR,hj,?_,?_,?_⟩
  · intro i a c
    change ((install M w ρ v hv).commands s i a c).length ≤ L
    rw [install_command]
    simp only [List.length_append]
    have ht := M.lenT a.1 a.1.property
    have hs := M.lenS a.2 a.2.property
    have h := hL (if c then ρ (s i) else s i)
    omega
  · intro i a c
    apply hp.restrict _ (mem_insert_self _ _)
    exact insert_subset hp.1 (install_ends M w ρ v hv s i a c)
  · intro i S hs hprot
    have hdiff : ∃ y, A.evalFrom y (v (s i)) ≠ A.evalFrom y (v (ρ (s i))) := by
      by_contra! he
      apply hρ (s i)
      apply Subtype.ext
      funext y
      simpa only [hv] using (he y).symm
    obtain ⟨t, ht, u, hu, he⟩ := M.occupancy hs hprot hdiff (hL _) (hL _)
    let a : Buttons M := (⟨t,ht⟩,⟨u,hu⟩)
    refine ⟨a, ?_⟩
    change ¬ (p ∈ A.act S ((install M w ρ v hv).commands s i a false) ↔
      p ∈ A.act S ((install M w ρ v hv).commands s i a true))
    rw [install_command, install_command]
    exact he

/-- B.4.45. The actual selector and any two distinct alternatives at each
slot provide the rules for every sample. -/
theorem install_frame (M : A.HitMenu b p) (ρ : Equiv.Perm F)
    (hρ : ∀ x, ρ x ≠ x) (v : F → List α)
    (hv : ∀ x : F, ∀ y, A.evalFrom y (v x) = x.val y)
    (hL : ∀ x, 2 * Fintype.card Q + (v x).length + b.length ≤ L)
    (hj : j < A.rank w) (hm : m * L ≤ W) (hd : d.length ≤ H)
    (hR : A.Protected (A.fullImage w) (H + m * L))
    (hs : A.Protected (A.fullImage w) (W + Z + d.length))
    (hp : A.Private (A.fullImage b) p (H + m * L + Z)) :
    Nonempty (Frame (install M w ρ v hv) w d m H L j W Z) :=
  ⟨⟨rfl, install_rules M ρ hρ v hv hL hj hR (hp.mono (Nat.le_add_right _ _)),
    hm, hd, hs, A.fullImage b, hp, install_ends M w ρ v hv⟩⟩

end Cerny.Phase.Game
