module

public import Cerny.CorrectionObserve
public import Cerny.CorrectionRepair
public import Cerny.CorrectionTail
public import Cerny.RecordsStrict

/-!
# S2. Transfer to a full physical chart

The first loss estimate includes an additive cost C. A deterministic repair
and tail remove that cost, with no further thinning of outputs.
-/

@[expose] public section
noncomputable section

namespace Cerny.Sparse

open Finset Cerny.Scale

variable {n : ℕ} {ι : Type*} {Ω Λ : Type} [Fintype Ω] [Fintype Λ]
    {A : DFA ι (Fin n)} {B h : List ι} {d E L : ℕ}
    {τ q M p C : ℝ} {t : FiniteLaw Ω} {T : Ω → Finset (Fin n)}
    {e : FiniteLaw Λ} {V : Λ → List ι} {μ : Fin n → ℝ}

/-- S2(3) from (4) and the statistical observation (6)–(7). The final
inequality holds for every new command satisfying the stated rank test. -/
theorem full_chart (z : Observation A B h d E L τ q M p C t T e V μ)
    (hs : A.Synchronizing) {c a K D : ℝ} {U : Finset (Fin n)}
    (hp : 0 < p) (hτ : 0 < τ) (hq : 0 < q) (hc : 0 < c) (ha : 0 < a)
    (haq : 4 * a ≤ q * (1 - τ) - τ)
    (ht : ∀ i, T i ⊆ A.fullImage B)
    (hg : ∀ x ∈ U, ((graph U t T c x).card : ℝ) ≤ D) (hD : 0 ≤ D)
    (hM : M ≤ τ * K) (hK : K + d < (A.rank B : ℝ))
    (hU : ((A.fullImage B \ U).card : ℝ) *
      (((1 + τ) / q) / A.rank B + (n : ℝ) ^ (-12:ℝ)) ≤ a)
    (hroom : ∀ w : List ι, (w.length : ℝ) ≤ L + K * (n : ℝ)^2 →
      A.rank B - A.rank (w ++ B) ≤ d) :
    ∃ (w : List ι) (D' : Ω × Λ → Finset (Fin n)),
      (w.length : ℝ) ≤ L + 2 * K * (n : ℝ)^2 + C ∧
      A.rank B - A.rank (w ++ B) ≤ d ∧
      Evidence (A.fullImage w) (t.prod e) D' (q * (1 - τ) - τ) (c * a) ((E + D) / a) ∧
      ∀ v : List ι, A.rank B - A.rank (w ++ v ++ B) ≤ d →
        loss A (t.prod e) D' v ≤ 2 * p * v.length := by
  obtain ⟨X, hx, hn, hk, hX⟩ := retain z hτ hq hc ha haq ht hg hD hM hK hU
  obtain ⟨u, hu, hu'⟩ := repair hs hx hn
  rw [Fintype.card_fin] at hu
  have hl : (u.length : ℝ) ≤ K * (n : ℝ)^2 := by
    have h2 : n.choose 2 ≤ n^2 := by have := DFA.twice_choose_two_le n; omega
    apply le_trans _ (mul_le_mul_of_nonneg_right hk (sq_nonneg (n : ℝ)))
    exact_mod_cast hu.trans (Nat.mul_le_mul_left _ h2)
  have hu0 : A.rank B - A.rank (h ++ u ++ B) ≤ d := by
    apply hroom (h ++ u)
    rw [List.length_append, Nat.cast_add]
    exact add_le_add (Nat.cast_le.mpr z.short) hl
  obtain ⟨f, hf, hlen, htest⟩ := loss_tail A (t.prod e) (lifted A T V)
    (fun w => A.rank B - A.rank (h ++ w ++ B) ≤ d) u hp hu0 (observation_loss z)
  refine ⟨h ++ (u ++ f), fun i => A.act (lifted A T V i) (u ++ f), ?_, hf, ?_, ?_⟩
  · rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add]
    have hshort : (h.length : ℝ) ≤ L := Nat.cast_le.mpr z.short
    linarith only [hshort, hlen, hl]
  · rw [A.fullImage_append, A.act_append, hu', ← A.act_append]
    exact hX.act A (u ++ f)
  · intro v hv
    apply htest v
    simpa only [List.append_assoc] using hv

end Cerny.Sparse
