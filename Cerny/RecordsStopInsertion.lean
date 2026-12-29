module

public import Cerny.RecordsStopArrays

/-!
# Subquadratic mixing. Insertion from the uniform entropy cap
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {T : ℕ} {ε : ℝ}

theorem entropy_floor_of_no_insertion (hn : ¬ Insertion A Y P T L ε) (hε : 0 ≤ ε)
    (i : ℕ) (hi : i * L ≤ T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (d : FiniteLaw Ω) (G : Ω → List ι),
      (∀ j, (G j).length ≤ i * L) ∧
      ∀ h : List ι, h.length + i * L ≤ T →
        (i : ℝ) * (ε ^ 2 / 16) ≤ P.mean (fun v => (arrayLaw A Y d G h v).entropy) := by
  induction i with
  | zero =>
    refine ⟨Unit, inferInstance, FiniteLaw.point (), fun _ => [], fun _ => Nat.zero_le _, ?_⟩
    intro h _
    rw [Nat.cast_zero, zero_mul]
    exact P.law.mean_nonneg (fun _ => FiniteLaw.entropy_nonneg _)
  | succ i ih =>
    simp only [Nat.succ_mul] at hi ⊢
    obtain ⟨Ω, hΩ, d, G, hg, he⟩ := ih (by omega)
    let K := T - (i * L + L)
    obtain ⟨Ξ, hΞ, p, H, I, hI, q, U, hH, hU, hgame⟩ := game A Y P d G K L
    have hbad : ¬ ∀ u : List ι, u.length ≤ L →
        p.mean (fun j => distance A Y P d G (H j) u) ≤ ε := by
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
    rw [Nat.cast_succ,add_mul,one_mul]
    simp_rw [array_lazy]
    refine lazy_gain P.law q (fun i => arrayLaw A Y d G h (P.word i))
      (fun i j => arrayLaw A Y d G (h ++ U j) (P.word i)) hε
      (he h (by omega)) ?_ htest
    intro j
    apply he
    rw [List.length_append]
    have hj := hU j
    omega

theorem EntropyCap.insertion {i : ℕ} {M : ℝ} (h : EntropyCap A Y T P M)
    (hi : i * L ≤ T) (hε : 0 ≤ ε)
    (hg : M < (i : ℝ) * (ε ^ 2 / 16)) :
    Insertion A Y P T L ε := by
  by_contra hn
  obtain ⟨Ω, hΩ, d, G, hlen, he⟩ := entropy_floor_of_no_insertion hn hε i hi
  have hx := he [] (by simpa using hi)
  simp only [arrayLaw,List.nil_append] at hx
  exact not_lt_of_ge (hx.trans (h Ω d G (fun i => (hlen i).trans hi))) hg

end Cerny.Short
