module

public import Cerny.RecordsStopLevels
public import Cerny.CorrectionRepair

/-!
# Common selector. An upper bound on roots with many disjoint pairs

Merge one independent seed set and return to the chart. Every
root whose pair was hit must either collide or enter the previous
level. A rank price controls the number of such roots.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {K s t : ℕ} {p₀ τ : ℝ} {b : List ι}

def numerous (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s t : ℕ) : Finset (Fin n) := by
  classical
  exact Y.filter fun x => Wide (eligible A K Y s x) t

def seedHit (A : DFA ι (Fin n)) (K : ℕ) (Y : Finset (Fin n)) (s : ℕ) (x : Fin n)
    (f : Fin n → Bool) : Prop :=
  ∃ S : Finset (Fin n), S.card = 2 ∧ eligible A K Y s x S ∧ S ⊆ Seeds.marked f

theorem seedHit_lost {x : Fin n} {f : Fin n → Bool} {v : List ι}
    (h : seedHit A K Y (s+1) x f)
    (hret : A.act Y v ⊆ Y)
    (hv : ∀ y ∈ Seeds.marked f, A.evalFrom y v = A.evalFrom A.start v)
    (hu : UniqueOrigin Y (fun y => A.evalFrom y v) x)
    (hl : A.evalFrom x v ∉ roots A K Y s) : False := by
  obtain ⟨S,hcard,⟨r,hr,hsize,hsub,hx,hs⟩,hf⟩ := h
  have hinj := hr.injective hsize hsub hx hret hu hl
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  exact hij (hinj (hs hi) (hs hj) ((hv i (hf hi)).trans (hv j (hf hj)).symm))

theorem seedHit_count (hA : A.Synchronizing) (hY : A.fullImage b ⊆ Y)
    (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (Y.card : ℝ) - (A.act Y v).card ≤ p₀ * v.length)
    (K s t : ℕ) (f : Fin n → Bool) :
    ∑ x ∈ numerous A K Y (s+1) t, flag (seedHit A K Y (s+1) x f) ≤
      2 * (p₀ * ((Seeds.marked f).card * ((n.choose 2 : ℕ) : ℝ) + b.length)) +
        (roots A K Y s).card := by
  classical
  obtain ⟨u,hu,he⟩ := Sparse.merge_to_root hA (Seeds.marked f) A.start
  rw [Fintype.card_fin] at hu
  let v := u ++ b
  have hret : A.act Y v ⊆ Y :=
    (A.act_subset_fullImage Y v).trans ((A.fullImage_append_subset u b).trans hY)
  have hv (x) (hx : x ∈ Seeds.marked f) : A.evalFrom x v = A.evalFrom A.start v := by
    simp only [v, DFA.evalFrom_of_append, he x hx]
  obtain ⟨I,hI,hgood⟩ := remove_bad_origins Y (roots A K Y s) (fun x => A.evalFrom x v)
  have hlow : ∑ x ∈ numerous A K Y (s+1) t, flag (seedHit A K Y (s+1) x f) ≤
      (I.card : ℝ) := by
    rw [← sum_setRow I]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (numerous A K Y (s+1) t))
      (fun x _ _ => (setRow_unit I).nonneg x))
    apply Finset.sum_le_sum
    intro x hx
    have hy : x ∈ Y := (Finset.mem_filter.mp hx).1
    by_cases h : x ∈ I
    · rw [setRow, ite_eq_left h]
      exact flag_le_one _
    · obtain ⟨hx',hh⟩ := hgood x hy h
      rw [setRow, ite_eq_right h, flag_of_false (fun hz => seedHit_lost hz hret hv hx' hh)]
  have hcount : (I.card : ℝ) ≤
      (2:ℝ) * (Y.card - (A.act Y v).card : ℕ) + (roots A K Y s).card := by
    exact_mod_cast hI
  rw [Nat.cast_sub (A.card_act_le _ _)] at hcount
  apply (hlow.trans hcount).trans
  apply add_le_add _ le_rfl
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (hprice _).trans
  apply mul_le_mul_of_nonneg_left _ hp
  rw [show v = u ++ b by rfl, List.length_append, Nat.cast_add]
  exact add_le_add (by exact_mod_cast hu) le_rfl

theorem numerous_bound (hA : A.Synchronizing) (hY : A.fullImage b ⊆ Y)
    (hp : 0 ≤ p₀)
    (hprice : ∀ v : List ι, (Y.card : ℝ) - (A.act Y v).card ≤ p₀ * v.length)
    (hτ : 0 ≤ τ) (hu : τ ≤ 1) (ht : 1 ≤ (t : ℝ) * τ^2) (K s : ℕ) :
    ((numerous A K Y (s+1) t).card : ℝ) * (1/2) ≤
      2 * (p₀ * (n * τ * n.choose 2 + b.length)) + (roots A K Y s).card := by
  classical
  let U := numerous A K Y (s+1) t
  let q := Seeds.law n hτ hu
  have hl (x : Fin n) (hx : x ∈ U) : (1 : ℝ)/2 ≤ q.prob (seedHit A K Y (s+1) x) :=
    Wide.hit (Finset.mem_filter.mp hx).2 hτ hu ht
  have hh := Finset.sum_le_sum hl
  rw [Finset.sum_const, nsmul_eq_mul] at hh
  unfold FiniteLaw.prob at hh
  rw [← q.mean_sum U (fun x f => flag (seedHit A K Y (s+1) x f))] at hh
  apply (hh.trans (q.mean_mono (seedHit_count hA hY hp hprice K s t))).trans_eq
  simp only [q, FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mul_mean,
    FiniteLaw.mean_mul, Seeds.mean_size]

end Cerny.Rowan
