module

public import Cerny.RecordsStopWide
public import Cerny.RecordsStopSparse

/-!
# Common selector. Transport to roots with many disjoint pairs

At a root without many pairs, fix one short list meeting all pairs.
Every singleton return avoiding the previous level must send one of
two fixed other labels into the list. The sparse-pair estimate bounds
the probability of this event without a union over the whole support.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {K s t : ℕ} {β ε : ℝ} {Q : Draw ι}

def badAt (A : DFA ι (Fin n)) (Y T : Finset (Fin n)) (x : Fin n)
    (w : List ι) : Prop :=
  ¬ UniqueOrigin Y (fun y => A.evalFrom y w) x ∨ A.evalFrom x w ∈ T

theorem badAt_count (A : DFA ι (Fin n)) (T : Finset (Fin n)) (hU : U ⊆ Y)
    (w : List ι) :
    ∑ x ∈ U, flag (badAt A Y T x w) ≤
      2 * ((Y.card - (A.act Y w).card : ℕ) : ℝ) + T.card := by
  obtain ⟨I,hI,ho⟩ := remove_bad_origins Y T (fun x => A.evalFrom x w)
  have hi : (I.card : ℝ) ≤ 2 * ((Y.card - (A.act Y w).card : ℕ) : ℝ) + T.card := by
    exact_mod_cast hI
  apply le_trans _ hi
  rw [← sum_setRow I]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U)
    (fun x _ _ => (setRow_unit I).nonneg x))
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : x ∈ I
  · rw [setRow, ite_eq_left h]
    exact flag_le_one _
  obtain ⟨hu,ht⟩ := ho x (hU hx) h
  simp [setRow, h, badAt, hu, ht]

theorem badAt_prob (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hb : (K:ℝ) < β * n)
    (hret : Q.Returns A Y) (hthin : thinOn A Y Q (2*t) ε)
    {x : Fin n} (hx : x ∈ roots A K Y (s+1)) :
    1 - 2 * ε ≤ Q.law.prob (fun i => badAt A Y
      (roots A K Y s ∪ numerous A K Y (s+1) t) x (Q.word i)) := by
  classical
  obtain ⟨hxy,r,⟨hr,hsize⟩,hsub,hrx⟩ := mem_possible.mp hx
  obtain ⟨y,z,hy,hz,hyx,hzx,hyz⟩ := hr.siblings hc hs hl hb hrx
  let V := numerous A K Y (s+1) t
  let T := roots A K Y s ∪ V
  have ht (a : Fin n) : ∃ U : Finset (Fin n), U.card ≤ 2*t ∧
      (a ∈ Y → a ∉ V → ∀ S : Finset (Fin n), S.card = 2 →
        eligible A K Y (s+1) a S → ∃ i ∈ S, i ∈ U) := by
    by_cases h : a ∈ Y ∧ a ∉ V
    · obtain ⟨U,hu,ha⟩ := transversal (P := eligible A K Y (s+1) a) (t := t)
        (fun he => h.2 (Finset.mem_filter.mpr ⟨h.1,he⟩))
      exact ⟨U,hu,fun _ _ => ha⟩
    exact ⟨∅, Nat.zero_le _, fun ha hb => (h ⟨ha,hb⟩).elim⟩
  choose S hS hhit using ht
  let blocked (a : Fin n) (i : Q.Ω) :=
    A.evalFrom x (Q.word i) ≠ A.evalFrom a (Q.word i) ∧
      A.evalFrom a (Q.word i) ∈ S (A.evalFrom x (Q.word i))
  have hh (i : Q.Ω) (hi : ¬badAt A Y T x (Q.word i)) : blocked y i ∨ blocked z i := by
    have hu := not_not.mp (not_or.mp hi).1
    have hout := (not_or.mp hi).2
    have hlow : A.evalFrom x (Q.word i) ∉ roots A K Y s :=
      fun hi' => hout (Finset.mem_union_left _ hi')
    have hhigh : A.evalFrom x (Q.word i) ∉ V :=
      fun hi' => hout (Finset.mem_union_right _ hi')
    have hinj := hr.injective hsize hsub hrx (hret i) hu hlow
    have he := hr.eligible hsize hsub hrx hy hz (hret i) hu hlow
    have hd : A.evalFrom y (Q.word i) ≠ A.evalFrom z (Q.word i) :=
      fun h => hyz (hinj (mem_rowSupport.mpr hy) (mem_rowSupport.mpr hz) h)
    obtain ⟨a,ha,ha'⟩ := hhit _ (hret i (A.mem_act.mpr ⟨x,hxy,rfl⟩)) hhigh _
      (Finset.card_pair hd) he
    rcases Finset.mem_insert.mp ha with h|h
    · exact Or.inl ⟨fun hx' => hyx (hu y (hsub (mem_rowSupport.mpr hy)) hx'.symm), h ▸ ha'⟩
    exact Or.inr ⟨fun hx' => hzx (hu z (hsub (mem_rowSupport.mpr hz)) hx'.symm),
      (Finset.mem_singleton.mp h) ▸ ha'⟩
  have h₁ := hthin x hxy y (hsub (mem_rowSupport.mpr hy)) S hS
  have h₂ := hthin x hxy z (hsub (mem_rowSupport.mpr hz)) S hS
  have h := (Q.law.prob_mono hh).trans
    ((Q.law.prob_or_le (blocked y) (blocked z)).trans (add_le_add h₁ h₂))
  rw [Q.law.prob_not (fun i => badAt A Y T x (Q.word i))] at h
  change _ ≤ Q.law.prob (fun i => badAt A Y T x (Q.word i))
  linarith only [h]

theorem spread {D : ℕ} (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hb : (K:ℝ) < β * n)
    (hret : Q.Returns A Y) (hthin : thinOn A Y Q (2*t) ε)
    (hloss : ∀ i, Y.card - (A.act Y (Q.word i)).card ≤ D) (s : ℕ) :
    ((roots A K Y (s+1)).card : ℝ) * (1 - 2 * ε) ≤
      2 * D + ((roots A K Y s).card : ℝ) + (numerous A K Y (s+1) t).card := by
  let T := roots A K Y s ∪ numerous A K Y (s+1) t
  let U := roots A K Y (s+1)
  have hh := Finset.sum_le_sum (s := U)
    (fun _ hx => badAt_prob hc hs hl hb hret hthin hx)
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  unfold FiniteLaw.prob at hh
  rw [← Q.law.mean_sum U (fun x i => flag (badAt A Y T x (Q.word i)))] at hh
  apply hh.trans
  apply Q.law.mean_le
  intro i
  apply (badAt_count A T (roots_subset A K Y (s+1)) (Q.word i)).trans
  rw [add_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hloss i)) (by norm_num))
    (by exact_mod_cast Finset.card_union_le _ _)

end Cerny.Rowan
