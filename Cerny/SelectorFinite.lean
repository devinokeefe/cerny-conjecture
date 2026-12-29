module

public import Cerny.SelectorBudgets

/-!
# Case B, Part 3.1. The private selector at one scale

The input consists of a single forced output and a protected dense set
at the indicated horizon. The two returned menus are chosen before the
history, the distinct maps, and the tests of occupancy.
-/

@[expose] public section

noncomputable section

open Cerny.Selector

namespace DFA

universe u

variable {ι : Type u} {n : ℕ} (A : DFA ι (Fin n))

structure PrivateSelector (β θ : ℝ) where
  p : Fin n
  b : List ι
  a : List ι
  lenB : b.length ≤ ⌊(n : ℝ) ^ (2 - 4096 * θ)⌋₊
  lenA : a.length ≤ ⌊(n : ℝ) ^ (2 - 40 * θ)⌋₊
  forced : A.ForcedHit b p ⌊(n : ℝ) ^ (2 - θ)⌋₊
  privateB : A.Private (A.fullImage b) p ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊
  privateAB : A.Private (A.fullImage (a ++ b)) p ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊
  small : ((A.wordFibre (a ++ b) p).card : ℝ) < β * n
  tests : A.HitMenu (a ++ b) p

variable {A} {δ β θ : ℝ}

theorem PrivateSelector.lenAB (h : A.PrivateSelector β θ) (hθ : 0 ≤ θ) :
    (h.a ++ h.b).length ≤ 2 * ⌊(n : ℝ) ^ (2 - 40 * θ)⌋₊ := by
  have hn : (1 : ℝ) ≤ n := by
    have hh := A.card_pos
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have hb := h.lenB.trans (budget_mono (θ := 40 * θ) hn (by linarith))
  rw [List.length_append, two_mul]
  exact Nat.add_le_add h.lenA hb

theorem ForcedHit.privateSelector {R : Finset (Fin n)} {p : Fin n} {b : List ι}
    (hf : A.ForcedHit b p ⌊(n : ℝ) ^ (2 - θ)⌋₊)
    (hb : b.length ≤ ⌊(n : ℝ) ^ (2 - 4096 * θ)⌋₊)
    (hc : A.StronglyConnected) (hs : A.Synchronizing) (hclass : A.LargeCongruences β)
    (hR : A.Protected R ⌊(n : ℝ) ^ (2 - θ)⌋₊) (hr : δ * n ≤ (R.card : ℝ))
    (hδ : 0 < δ) (hβ : 0 < β) (hθ : 0 ≤ θ) (ht : θ ≤ 1 / 100000)
    (hl₀ : 8 ≤ (n : ℝ) ^ θ) (hl₁ : 32 < δ * (n : ℝ) ^ θ)
    (hl₂ : 4 < δ * β * (n : ℝ) ^ θ) : Nonempty (A.PrivateSelector β θ) := by
  have hn0 : (0 : ℝ) < n := by
    have hh := A.card_pos
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (Nat.cast_pos.mp hn0)
  have hne : R.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp ((mul_pos hδ hn0).trans_le hr))
  let s := (n : ℝ) ^ θ
  have hpow : s ^ 41 ≤ (n : ℝ) := size_power hn ht
  let B := ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊
  let T := ⌊(n : ℝ) ^ (2 - θ)⌋₊
  have hb' : b.length ≤ B := hb.trans (budget_mono hn (by linarith))
  have hB : (B : ℝ) ≤ (n : ℝ) ^ 2 / s ^ 4 := by
    have he : (n : ℝ) ^ (2 - 4 * θ) = (n : ℝ) ^ 2 / s ^ 4 := by
      simpa only [Nat.cast_ofNat] using budget_eq hn0 θ 4
    exact (Nat.floor_le (by positivity)).trans_eq he
  have hT : T = ⌊(n : ℝ) ^ 2 / s⌋₊ := by
    unfold T s
    rw [Real.rpow_sub hn0, Real.rpow_two]
  have hbudget : firstSteps n s * n + passages s * (b.length + B + n) + b.length ≤ T := by
    rw [hT]
    exact first_budget hl₀ hpow hb' hB
  have hcomp (j : ℕ) (hj : j ≤ n) : A.WordComparison (j * n) ((j : ℝ) / (2 * n)) := by
    simpa only [Fintype.card_fin] using hc.short_comparison
      (J := j) (by rwa [Fintype.card_fin])
  have hpriv : A.Private (A.fullImage b) p B := by
    apply hf.private_of_comparison (m := passages s) hc hne hR
      (hcomp _ (firstSteps_le _ hl₀)) (by positivity)
    · rwa [Fintype.card_fin]
    rw [Fintype.card_fin]
    exact first_gain hδ hl₀ hpow hr hl₁
  have hsec : secondSteps n s * n ≤ ⌊(n : ℝ) ^ (2 - 40 * θ)⌋₊ := by
    have he : (n : ℝ) ^ (2 - 40 * θ) = (n : ℝ) ^ 2 / s ^ 40 := by
      simpa only [Nat.cast_ofNat] using budget_eq hn0 θ 40
    rw [he]
    exact second_budget n hl₀
  have hfit : secondSteps n s * n + b.length ≤ T := by
    have hl : secondSteps n s * n ≤ B := hsec.trans (budget_mono hn (by linarith))
    have hm := Nat.mul_le_mul_right (b.length + B + n) (passages_pos hl₀)
    rw [one_mul] at hm
    change b.length + B + n ≤ passages s * (b.length + B + n) at hm
    omega
  obtain ⟨a, ha, hpa, hsm⟩ := hf.small_extension hne hR hpriv
    (hcomp _ (secondSteps_le _ hl₀)) (by positivity) hfit
    (second_gain hδ hβ hl₀ hpow hr hl₂)
  obtain ⟨M⟩ := A.exists_hitMenu hc hs hclass hpa.1 hsm
  rw [Fintype.card_fin] at hsm
  exact ⟨⟨p, b, a, hb, ha.trans hsec, hf, hpriv, hpa, hsm, M⟩⟩

end DFA
