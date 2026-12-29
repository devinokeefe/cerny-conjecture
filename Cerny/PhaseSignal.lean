module

public import Cerny.PhaseDeviation
public import Cerny.PhaseRead

/-!
# B.3.6. Agreement of averaged signals with the two terminal counts
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset Game

variable {α Q : Type*} [DecidableEq Q] [Fintype Q] {A : DFA α Q}
    {T S Y : Finset Q} {H : ℕ}

open scoped Classical in
def compatible (A : DFA α Q) (T : Finset Q) (H : ℕ) : Finset Q :=
  univ.filter fun y => ∀ x ∈ T, ∀ w : List α, w.length ≤ H →
    A.evalFrom y w = A.evalFrom x w → y = x

lemma private_compatible (hp : A.Protected T H) {x : Q} (hx : x ∈ T) :
    A.Private (compatible A T H) x H := by
  classical
  constructor
  · exact mem_filter.mpr ⟨mem_univ _,fun y hy w hw he => hp w hw hx hy he⟩
  · exact fun w hw y hy => (mem_filter.mp hy).2 _ hx w hw

lemma subset_compatible (hp : A.Protected (S ∪ T) H) :
    S ⊆ compatible A T H := by
  classical
  intro y hy
  exact mem_filter.mpr ⟨mem_univ _,fun x hx w hw he =>
    hp w hw (mem_union_left _ hy) (mem_union_right _ hx) he⟩

namespace Batch

variable {d w : List α} {P : List α → Prop} {J M : ℕ}
    (X : Batch A (A.act T d) (A.act Y d) w P J M)

def output (i : Fin M) (x : Q) :=
  A.evalFrom (A.evalFrom x d) (X.G i ++ w)

def tally (S : Finset Q) (i : Fin M) (x : Q) : ℝ :=
  ∑ y ∈ A.act S d, flag (A.evalFrom y (X.G i ++ w) = X.output i x)

omit [Fintype Q] in
/-- B.3.6.1. At each marked point the averaged tally is exactly its
membership bit plus the reading of the noise column. -/
theorem tally_identity (hm : 0 < M) (hp : A.Protected (S ∪ T) H)
    (hs : S ⊆ Y) (hd : d.length ≤ H) {x : Q} (hx : x ∈ T) :
    (average hm).mean (fun i => X.tally S i x) =
      flag (x ∈ S) + ∑ y ∈ A.act S d, X.noise hm (A.evalFrom x d) y := by
  have he (y : Q) (hy : y ∈ A.act S d) :
      (average hm).mean (fun i => flag (A.evalFrom y (X.G i ++ w) = X.output i x)) =
        flag (y = A.evalFrom x d) + X.noise hm (A.evalFrom x d) y :=
    X.split hm _ (A.act_mono hs d hy)
  unfold tally
  rw [FiniteLaw.mean_sum, sum_congr rfl he, sum_add_distrib, sum_flag_mem,
    mem_iff_act hp hd subset_union_left (mem_union_right _ hx)]

omit [Fintype Q] in
lemma output_inj (i : Fin M) (hp : A.Protected T H) (hd : d.length ≤ H) :
    Set.InjOn (X.output i) ↑T := by
  intro x hx y hy he
  apply hp d hd hx hy
  exact X.inj i (A.mem_act.mpr ⟨x,hx,rfl⟩) (A.mem_act.mpr ⟨y,hy,rfl⟩) he

lemma tally_deviation (i : Fin M) (hp : A.Protected T H) (hd : d.length ≤ H)
    (hc : S.card ≤ A.rank w) :
    ∑ x ∈ T, |X.tally S i x - 1| ≤
      2 * ((A.rank w : ℝ) - (A.act S (d ++ (X.G i ++ w))).card) := by
  rw [DFA.act_append]
  apply tested_deviation _ _ (X.output_inj i hp hd) (S := A.fullImage w)
  · intro x _
    unfold output
    rw [DFA.evalFrom_of_append]
    exact A.mem_act.mpr ⟨_,mem_univ _,rfl⟩
  · rw [DFA.act_append]
    exact A.act_subset_fullImage _ _
  · exact (A.card_act_le S d).trans hc

theorem total_signal (hm : 0 < M) (hp : A.Protected (S ∪ T) H)
    (hs : S ⊆ Y) (hd : d.length ≤ H) (hc : S.card ≤ A.rank w)
    {E : ℝ} (hloss : ∀ i, (A.rank w : ℝ) - (A.act S (d ++ (X.G i ++ w))).card ≤ E) :
    ∑ x ∈ T, |flag (x ∈ S) +
      (∑ y ∈ A.act S d, X.noise hm (A.evalFrom x d) y) - 1| ≤ 2 * E := by
  have hb (x : Q) (hx : x ∈ T) :
      |flag (x ∈ S) + (∑ y ∈ A.act S d, X.noise hm (A.evalFrom x d) y) - 1| ≤
        (average hm).mean (fun i => |X.tally S i x - 1|) := by
    rw [← X.tally_identity hm hp hs hd hx]
    simpa only [FiniteLaw.mean_sub, FiniteLaw.mean_const] using
      (average hm).abs_mean_le (fun i => X.tally S i x - 1)
  apply (sum_le_sum hb).trans
  rw [← FiniteLaw.mean_sum]
  exact (average hm).mean_le fun i =>
    (X.tally_deviation i (hp.restrict subset_union_right) hd hc).trans
      (mul_le_mul_of_nonneg_left (hloss i) (by norm_num))

end Batch

end Cerny.Phase.Lists
