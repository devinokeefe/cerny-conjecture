module

public import Cerny.SelectorCompulsion
public import Cerny.SelectorTest
public import Cerny.RecordsRatio

/-!
# Case B, Part 3.1. First-hit counting for a forced output

If qb is different from p but merges with p, a suitable loop u at q
sends every b-antecedent of p to q. Before the i-th passage through the
loop, compulsion supplies a fresh antecedent. These witnesses are
distinct because after reaching q they can never be antecedents again.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v}

/-- Repetition in word order. -/
def repeatWord (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => repeatWord u k ++ u

@[simp] theorem repeatWord_length (u : List α) (k : ℕ) :
    (repeatWord u k).length = k * u.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => rw [repeatWord, List.length_append, ih, Nat.succ_mul]

variable {A : DFA α σ}

theorem stays_after_hit {u v b : List α} {p q x : σ}
    (hloop : A.evalFrom q u = q) (hstep : ∀ y, A.evalFrom y b = p → A.evalFrom y u = q)
    {i j : ℕ} (h : A.evalFrom x (v ++ repeatWord u i ++ b) = p)
    (hij : i < j) : A.evalFrom x (v ++ repeatWord u j) = q := by
  induction j, hij using Nat.le_induction with
  | base =>
    rw [repeatWord, ← List.append_assoc, evalFrom_of_append]
    exact hstep _ (by rwa [evalFrom_of_append] at h)
  | succ j _ ih =>
    rw [repeatWord, ← List.append_assoc, evalFrom_of_append, ih, hloop]

variable [Fintype σ] [DecidableEq σ]

theorem ForcedHit.many_antecedents {u v b : List α} {p q : σ} {T m : ℕ}
    (h : A.ForcedHit b p T)
    (hloop : A.evalFrom q u = q) (hne : A.evalFrom q b ≠ p)
    (hstep : ∀ y, A.evalFrom y b = p → A.evalFrom y u = q)
    (hbudget : v.length + m * u.length + b.length ≤ T) :
    m ≤ (A.wordFibre (v ++ repeatWord u m) q).card := by
  have he (i : Fin m) : ∃ x, A.evalFrom x (v ++ repeatWord u i.val ++ b) = p := by
    apply A.mem_fullImage.mp
    apply h
    rw [List.length_append, repeatWord_length]
    have := Nat.mul_le_mul_right u.length i.isLt.le
    omega
  choose x hx using he
  have hal (i : Fin m) : x i ∈ A.wordFibre (v ++ repeatWord u m) q :=
    A.mem_wordFibre.mpr (stays_after_hit hloop hstep (hx i) i.isLt)
  have hn (i j : Fin m) (hij : i < j) : x i ≠ x j := by
    intro heq
    have hz := stays_after_hit hloop hstep (hx i) (show i.val < j.val from hij)
    have hp := hx j
    rw [← heq, evalFrom_of_append, hz] at hp
    exact hne hp
  let g : Fin m → ↥(A.wordFibre (v ++ repeatWord u m) q) := fun i => ⟨x i, hal i⟩
  have hi : Function.Injective g := by
    intro i j heq
    have heq' : x i = x j := congrArg Subtype.val heq
    exact le_antisymm (le_of_not_gt (fun hlt => hn j i hlt heq'.symm))
      (le_of_not_gt (fun hlt => hn i j hlt heq'))
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective g hi

theorem hits_singleton (A : DFA α σ) (w : List α) (p : σ) :
    A.hits Finset.univ w {p} = A.wordFibre w p := by
  ext x
  simp

omit [Fintype σ] in
theorem Protected.hits_le_one {R : Finset σ} {L : ℕ}
    (h : A.Protected R L) {w : List α} (hw : w.length ≤ L) (p : σ) :
    (A.hits R w {p}).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxR, he⟩ := A.mem_hits.mp hx
  obtain ⟨hyR, he'⟩ := A.mem_hits.mp hy
  exact h w hw hxR hyR ((Finset.mem_singleton.mp he).trans (Finset.mem_singleton.mp he').symm)

/-- Use the comparison only once, against the singleton test at the end of b. -/
theorem WordComparison.sparse_fibre {L H : ℕ} {c : ℝ} {R : Finset σ}
    (h : A.WordComparison L c) (hne : R.Nonempty) (hp : A.Protected R H)
    (b : List α) (q : σ) (hb : L + b.length ≤ H) :
    ∃ v : List α, v.length ≤ L ∧
      c * (R.card : ℝ) * (A.wordFibre (v ++ b) q).card ≤ Fintype.card σ := by
  obtain ⟨v, hv, hs⟩ := h.select_fraction R Finset.univ {q} hne b
  rw [hits_singleton, Finset.card_univ] at hs
  have hu := hp.hits_le_one (w := v ++ b) (by rw [List.length_append]; omega) q
  refine ⟨v, hv, hs.trans ?_⟩
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) (by exact_mod_cast hu)

end DFA
