module

public import Cerny.PhaseRowanMark
public import Cerny.PhaseRowanSelector
public import Cerny.PhaseRowanEntropy

/-!
# Rowan. Decoding outside a single exceptional set
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Finset Real Stat
open scoped Classical

variable {n k : ℕ} {Ω : Type*} [Fintype Ω] {Y H : Finset (Fin n)}
    {d : FiniteLaw Ω} {P : Ω → Fin n → ℝ} {Z : Ω → Fin n → ℕ} {u L : ℝ}

/-- A code suffices if it distinguishes all the rounded readings off H. -/
theorem record_of_code (hu : 0 ≤ u) (h : ∀ i, Rounded (P i) k u (Z i))
    {T : Type} [Fintype T] (A : Ω → T) (hc : (d.transport A).entropy ≤ L)
    (he : ∀ i j, A i = A j → ∀ x ∈ Y, x ∉ H → Z i x = Z j x) :
    Recorded d P Y H (2 * k) u L := by
  obtain ⟨i₀⟩ := d.exists_sample
  let pick := fun t => if ht : ∃ i, A i = t then ht.choose else i₀
  have hp (i : Ω) : A (pick (A i)) = A i := by
    have hi : ∃ j, A j = A i := ⟨i, rfl⟩
    rw [show pick (A i) = hi.choose by simp only [pick, dite_eq_left hi]]
    exact hi.choose_spec
  let f := fun t x => min (castRow (Z (pick t)) x) (2 * k)
  refine ⟨T, inferInstance, A, f, hc, ?_, ?_⟩
  · intro t x
    exact ⟨le_min (Nat.cast_nonneg _) (by positivity), min_le_right _ _⟩
  intro i x hx hh
  unfold f castRow
  rw [he _ _ (hp i) x hx hh]
  exact (h i).cap hu x

variable {ι : Type*} {A : DFA ι (Fin n)} {V : Finset (Fin n)}

omit [Fintype Ω] in
/-- R6.1. At most twice the ordinary rank loss plus the discarded
support size is lost when pulling calibrated readings back. -/
theorem decode_origins {v : List ι} (hv : A.act Y v ⊆ Y)
    (hs : ∀ i, rowSupport (castRow (Z i)) ⊆ Y)
    {T : Type} (f : Ω → T)
    (hc : ∀ i j, f i = f j → ∀ x ∈ Y, x ∉ V →
      A.pushRow v (castRow (Z i)) x = A.pushRow v (castRow (Z j)) x) :
    ∃ H ⊆ Y, H.card ≤ 2 * (Y.card - (A.act Y v).card) + V.card ∧
      ∀ i j, f i = f j → ∀ x ∈ Y, x ∉ H → Z i x = Z j x := by
  obtain ⟨I, hi, hgood⟩ := remove_bad_origins Y V (fun x => A.evalFrom x v)
  refine ⟨Y ∩ I, inter_subset_left, (card_le_card inter_subset_right).trans hi, ?_⟩
  intro i j hij x hx hbad
  obtain ⟨hu, hn⟩ := hgood x hx (fun h => hbad (mem_inter.mpr ⟨hx, h⟩))
  have hm := hv (A.mem_act.mpr ⟨x, hx, rfl⟩)
  have he := hc i j hij _ hm hn
  rw [pushRow_at_unique (hs i) hu, pushRow_at_unique (hs j) hu] at he
  exact Nat.cast_injective (R := ℝ) he

variable {U : Finset (Fin n)} {C : ℕ} {F : Draw ι} {p : Fin n → ℝ} {c D ρ : ℝ}

theorem Floor.answers (f : Floor A Y U F p C c D ρ) {v : List ι}
    {M : Fin n → ℕ} (h : Rounded (A.pushRow v p) k u M) (hu : u ≤ 1)
    (hv : A.act Y v ⊆ Y) : rowSupport (castRow M) ⊆ Y ∧ ∑ x, M x ≤ 2 * n := by
  refine ⟨support_subset_iff.mpr fun x hx => h.zero x (f.stays hv x hx), ?_⟩
  have he := Finset.sum_le_sum (s := univ) fun x _ => h.upper hu x
  rw [← mul_sum, A.pushRow_sum, f.mass] at he
  have hc : Y.card ≤ n := (card_le_univ Y).trans_eq (Fintype.card_fin n)
  unfold castRow at he
  have hm : ∑ x, M x ≤ 2 * Y.card := by exact_mod_cast he
  exact hm.trans (Nat.mul_le_mul_left _ hc)

end Cerny.Rowan
