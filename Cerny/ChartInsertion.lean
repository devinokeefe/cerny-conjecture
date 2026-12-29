module

public import Cerny.ChartMap
public import Cerny.PhaseMinimax

/-!
# Case B, Part 6.1. Whole-map insertion from finite growth

At stage i the same suffix law has entropy at least i ε²/16 after
every prefix fitting the remaining length budget. A finite game either
produces the required independent prefix law or supplies an insertion
law separating every prefix of one step shorter budget. A fair coin
then advances the entropy floor. This argument requires no saddle
point involving entropy and no truncation of long words.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α : Type*} {n : ℕ} (A : DFA α (Fin n))

theorem insertion_game {Ω : Type*} [Fintype Ω] (d : FiniteLaw Ω) (G : Ω → List α)
    (K L : ℕ) :
    ∃ (Ξ : Type) (_ : Fintype Ξ) (p : FiniteLaw Ξ) (H : Ξ → List α)
      (I : Type) (_ : Fintype I) (q : FiniteLaw I) (U : I → List α),
      (∀ i, (H i).length ≤ K) ∧ (∀ j, (U j).length ≤ L) ∧
      ∀ (h u : List α), h.length ≤ K → u.length ≤ L →
        p.mean (fun i => insertionDistance A d G (H i) u) ≤
          q.mean (fun j => insertionDistance A d G h (U j)) := by
  obtain ⟨Ξ, hΞ, heΞ, H, hH, hrep⟩ := exists_short_menu A K
  obtain ⟨I, hI, heI, U, hU, urep⟩ := exists_short_menu A L
  obtain ⟨p, q, hgame⟩ := Phase.finite_minimax
    (fun i j => insertionDistance A d G (H i) (U j))
  refine ⟨Ξ, hΞ, p, H, I, hI, q, U, hH, hU, ?_⟩
  intro h u hh hu
  obtain ⟨i, hi⟩ := hrep h hh
  obtain ⟨j, hj⟩ := urep u hu
  have e₁ (a : Ξ) := insertion_congr (A := A) d G (h := H a) (h' := H a) (fun _ => rfl) hj
  have e₂ (b : I) := insertion_congr (A := A) d G hi (u := U b) (u' := U b) (fun _ => rfl)
  simp_rw [e₁, e₂]
  exact hgame i j

/-- The suffix and prefix have separate finite laws. The two words cost
at most T even together. The same laws work for every insertion through L. -/
def WholeInsertion (T L : ℕ) (ε : ℝ) : Prop :=
  ∃ (Ξ : Type) (_ : Fintype Ξ) (p : FiniteLaw Ξ) (H : Ξ → List α)
    (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (G : Ω → List α),
    (∀ i j, (H i).length + L + (G j).length ≤ T) ∧
    ∀ u : List α, u.length ≤ L →
      p.mean (fun i => insertionDistance A d G (H i) u) ≤ ε

variable {A} {T L : ℕ} {ε : ℝ}

theorem entropy_floor_of_no_insertion (hn : ¬ WholeInsertion A T L ε) (hε : 0 ≤ ε)
    (i : ℕ) (hi : i * L ≤ T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (G : Ω → List α),
      (∀ j, (G j).length ≤ i * L) ∧
      ∀ h : List α, h.length + i * L ≤ T →
        (i : ℝ) * (ε ^ 2 / 16) ≤ (mapOutput A d G h).entropy := by
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, FiniteLaw.point (), fun _ => [], fun _ => Nat.zero_le _, ?_⟩
    intro h _
    rw [Nat.cast_zero, zero_mul]
    exact FiniteLaw.entropy_nonneg _
  | succ i ih =>
    simp only [Nat.succ_mul] at hi ⊢
    obtain ⟨Ω, hΩ, d, G, hg, he⟩ := ih (by omega)
    let K := T - (i * L + L)
    obtain ⟨Ξ, hΞ, p, H, I, hI, q, U, hH, hU, hgame⟩ := insertion_game A d G K L
    have hbad : ¬ ∀ u : List α, u.length ≤ L →
        p.mean (fun j => insertionDistance A d G (H j) u) ≤ ε := by
      intro hgood
      apply hn
      refine ⟨Ξ, hΞ, p, H, Ω, hΩ, d, G, ?_, hgood⟩
      intro a b
      have hh := hH a
      have hgb := hg b
      unfold K at hh
      omega
    push Not at hbad
    obtain ⟨u, hu, hgap⟩ := hbad
    refine ⟨(Bool × I) × Ω, inferInstance, (FiniteLaw.fairCoin.prod q).prod d,
      lazyWords U G, lazyWords_length hU hg, ?_⟩
    intro h hh
    have hhk : h.length ≤ K := by unfold K; omega
    have htest := hgap.le.trans (hgame h u hhk hu)
    simp only [insertion_eq_lone] at htest
    rw [mapOutput_lazy, Nat.cast_succ, add_mul, one_mul]
    apply FiniteLaw.lazy_entropy_gain q _ _ hε (he h (by omega)) _ htest
    intro j
    apply he
    rw [List.length_append]
    have hj := hU j
    omega

/-- Finite insertion bound at any pair of natural budgets. -/
theorem wholeInsertion_of_growth {i : ℕ} (hi : i * L ≤ T) (hε : 0 ≤ ε)
    (hg : Real.log (A.shortMaps T).card < (i : ℝ) * (ε ^ 2 / 16)) :
    WholeInsertion A T L ε := by
  by_contra hn
  obtain ⟨Ω, hΩ, d, G, hlen, he⟩ := entropy_floor_of_no_insertion hn hε i hi
  exact not_lt_of_ge ((he [] (by simpa using hi)).trans
    (mapOutput_entropy_le A d G [] (fun j => by simpa using (hlen j).trans hi))) hg

end Cerny
