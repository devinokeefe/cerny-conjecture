module

public import Cerny.SelectorFan
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin

/-!
# B.3.4. A slowly growing family of protected tuples

At stage t the permitted reaching length is (t+1)L. The common
continuation reserve is J minus this cost. The cardinality bound counts
distinct tuples. It is independent of the alphabet size.
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

variable {I α Q : Type*} {A : DFA α Q} {q : I → Q}
    {P : (I → Q) → Prop} {L J K : ℕ} {F : Finset (I → Q)}

def move (A : DFA α Q) (x : I → Q) (v : List α) : I → Q := fun i => A.evalFrom (x i) v

@[simp] lemma move_nil (A : DFA α Q) (x : I → Q) : move A x [] = x := by
  funext i
  simp [move]

lemma move_append (A : DFA α Q) (x : I → Q) (u v : List α) :
    move A x (u ++ v) = move A (move A x u) v := by
  funext i
  exact DFA.evalFrom_of_append _ _ _ _

structure Family (A : DFA α Q) (q : I → Q) (P : (I → Q) → Prop) (L H : ℕ)
    (F : Finset (I → Q)) : Prop where
  valid : ∀ x ∈ F, P x
  reaches : ∀ x ∈ F, ∃ v : List α, v.length ≤ L ∧ move A q v = x
  safe : ∀ v : List α, v.length ≤ H → Set.InjOn (fun x : I → Q => move A x v) ↑F

lemma plateau (f : ℕ → ℕ) (hk : 0 < K) (h₀ : 0 < f 0) (hK : f K ≤ 2 ^ K) :
    ∃ t < K, f (t+1) ≤ 2 * f t := by
  by_contra! h
  have hh (t : ℕ) (ht : t ≤ K) : 2 ^ t ≤ f t := by
    induction t with
    | zero => exact h₀
    | succ t ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans (h t ht).le
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ'] at hK
  exact (h t (Nat.lt_succ_self t)).not_ge (hK.trans (Nat.mul_le_mul_left 2 (hh t (by omega))))

/-- At a plateau every extension of the family by L letters can be
charged to twice its original size. -/
structure Plateau (A : DFA α Q) (q : I → Q) (P : (I → Q) → Prop) (L J : ℕ) where
  cost : ℕ
  room : cost + L ≤ J
  F : Finset (I → Q)
  nonempty : F.Nonempty
  family : Family A q P cost (J - cost) F
  ceiling : ∀ S, Family A q P (cost + L) (J - (cost + L)) S → S.card ≤ 2 * F.card

variable [Fintype I] [Fintype Q]

/-- B.3.4.1. Maximize at each stage, then use the elementary doubling
bound. Any seed in the first stage suffices. -/
theorem exists_plateau (hk : 0 < K) (hsize : Fintype.card Q ^ Fintype.card I ≤ 2 ^ K)
    (hroom : (K + 1) * L ≤ J)
    (seed : ∃ v : List α, v.length ≤ L ∧ P (move A q v)) :
    Nonempty (Plateau A q P L J) := by
  classical
  obtain ⟨u, hu, hp⟩ := seed
  let cost (t : ℕ) := (t + 1) * L
  have hmax (t : ℕ) :
      ∃ S : Finset (I → Q), S.Nonempty ∧ Family A q P (cost t) (J - cost t) S ∧
        ∀ T, Family A q P (cost t) (J - cost t) T → T.card ≤ S.card := by
    let B := (univ : Finset (Finset (I → Q))).filter (Family A q P (cost t) (J - cost t))
    have h₀ : Family A q P (cost t) (J - cost t) {move A q u} := by
      refine ⟨?_, ?_, ?_⟩
      · simpa using hp
      · intro x hx
        refine ⟨u, hu.trans ?_, (mem_singleton.mp hx).symm⟩
        unfold cost
        rw [Nat.succ_mul]
        omega
      · intro v hv x hx y hy _
        exact (mem_singleton.mp hx).trans (mem_singleton.mp hy).symm
    have h₁ : {move A q u} ∈ B := mem_filter.mpr ⟨mem_univ _, h₀⟩
    obtain ⟨S, hS, h⟩ := exists_max_image B card ⟨_,h₁⟩
    refine ⟨S, card_pos.mp ?_, (mem_filter.mp hS).2, ?_⟩
    · have := h _ h₁
      simpa using this
    · exact fun T ht => h T (mem_filter.mpr ⟨mem_univ _, ht⟩)
  choose S hn hf hx using hmax
  have hK : (S K).card ≤ 2 ^ K := by
    apply (card_le_univ _).trans
    rwa [Fintype.card_fun]
  obtain ⟨t, ht, hg⟩ := plateau (fun t => (S t).card) hk (card_pos.mpr (hn 0)) hK
  have he : cost t + L = cost (t + 1) := by
    unfold cost
    rw [Nat.succ_mul (t+1)]
  refine ⟨⟨cost t, ?_, S t, hn t, hf t, ?_⟩⟩
  · rw [he]
    exact (Nat.mul_le_mul_right L (show t + 1 + 1 ≤ K + 1 by omega)).trans hroom
  · rw [he]
    exact fun T hT => (hx _ _ hT).trans hg

end Cerny.Phase.Tuple
