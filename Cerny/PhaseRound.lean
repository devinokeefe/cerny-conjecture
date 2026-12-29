module

public import Cerny.PhaseRules
public import Cerny.PhaseChoice

/-!
# B.4. A temporary protected set
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {k m r H L j : ℕ} {T α Q : Type*} [DecidableEq Q]

def anchor (k : ℕ) : Bits k := fun _ => false

def Board.freq (B : Board m T α Q) (P : Draft k m T r) (x : Q) : ℝ :=
  (fair k).prob (fun b => x ∈ B.state P b)

def rounded (S D : Finset Q) (a : Q → ℝ) (q : ℝ) : Finset Q :=
  (S \ D) ∪ D.filter (fun x => q < a x)

lemma rounded_subset (S D : Finset Q) (a : Q → ℝ) (q : ℝ) :
    rounded S D a q ⊆ S ∪ D := by
  intro x hx
  rcases mem_union.mp hx with h | h
  · exact mem_union_left _ (mem_sdiff.mp h).1
  · exact mem_union_right _ (mem_filter.mp h).1

lemma rounded_nonempty {S D : Finset Q} (a : Q → ℝ) (q : ℝ)
    (h : D.card < S.card) : (rounded S D a q).Nonempty := by
  have hh : (S \ D).Nonempty :=
    sdiff_nonempty.mpr (fun he => h.not_ge (card_le_card he))
  exact hh.mono subset_union_left

lemma rounded_mark {S D : Finset Q} {a : Q → ℝ} {q : ℝ} {x : Q} (hx : x ∈ D) :
    x ∈ rounded S D a q ↔ q < a x := by simp [rounded, hx]

lemma rounded_fresh {S D : Finset Q} {A : DFA α Q} {v : List α} {x : Q}
    (a : Q → ℝ) (q : ℝ) (hx : x ∉ A.act D v) :
    x ∈ A.act (rounded S D a q) v ↔ x ∈ A.act S v := by
  have hu (y : Q) (he : A.evalFrom y v = x) : y ∉ D :=
    fun hy => hx (A.mem_act.mpr ⟨y, hy, he⟩)
  constructor
  · intro h
    obtain ⟨y, hy, he⟩ := A.mem_act.mp h
    exact A.mem_act.mpr ⟨y, (mem_union.mp (rounded_subset _ _ _ _ hy)).resolve_right (hu y he), he⟩
  · intro h
    obtain ⟨y, hy, he⟩ := A.mem_act.mp h
    exact A.mem_act.mpr ⟨y, mem_union_left _ (mem_sdiff.mpr ⟨hy, hu y he⟩), he⟩

variable {B : Board m T α Q} {P : Draft k m T r} {D : Finset Q}
    [Fintype Q]

def temporary (B : Board m T α Q) (P : Draft k m T r) (D : Finset Q) (q : ℝ) :=
  rounded (B.state P (anchor k)) D (B.freq P) q

/-- B.4.33. On a branch carrying an old mark to p, the branch mean is
the old frequency, and the temporary answer is the predicted bit. -/
theorem Safe.old_branch (hs : Safe B P D H L) (hr : Rules B H L j) (h : r < m)
    (d : T) (c : Bool) (q : ℝ) (ho : B.p ∈ B.A.act D (B.C ⟨r,h⟩ d c)) :
    ∃ x ∈ D, B.beta P h d c = B.freq P x ∧
      (B.p ∈ B.A.act (temporary B P D q) (B.C ⟨r,h⟩ d c) ↔ q < B.freq P x) := by
  obtain ⟨x, hx, he⟩ := B.A.mem_act.mp ho
  refine ⟨x, hx, ?_, ?_⟩
  · have hh : B.test P h d c = fun b => x ∈ B.state P b := by
      funext b
      apply propext
      unfold Board.test
      rw [← he]
      exact mem_iff_act (hs.protected h b) (hr.len _ _ _) subset_union_left
        (mem_union_right _ hx)
    rw [Board.beta, hh, Board.freq]
  · unfold temporary
    rw [← he]
    exact (mem_iff_act (hs.protected h (anchor k)) (hr.len _ _ _)
      (rounded_subset _ _ _ _) (mem_union_right _ hx)).trans (rounded_mark hx)

/-- B.4.34. Either create a binary cut, or choose an unused mark with
at least a third of a unit of discrepancy from the fixed anchor. -/
theorem Safe.branch (hs : Safe B P D H L) (hr : Rules B H L j) (h : r < m)
    (hj : D.card < j) {τ : ℝ} (hτ : τ = 1 / (12 * j)) :
    ∃ d, τ ≤ |B.beta P h d true - B.beta P h d false| ∨
      ∃ c, B.p ∉ B.A.act D (B.C ⟨r,h⟩ d c) ∧
        1/3 ≤ |flag (B.test P h d c (anchor k)) - B.beta P h d c| := by
  obtain ⟨q, hq, hq', hd⟩ := choose_threshold D (B.freq P) hj hτ
  let U := temporary B P D q
  have hu : U.Nonempty :=
    rounded_nonempty _ _ (hj.trans (hr.many P (anchor k)))
  have hp : B.A.Protected U L :=
    (hs.protected h (anchor k)).restrict (rounded_subset _ _ _ _)
  obtain ⟨d, htest⟩ := hr.menu ⟨r,h⟩ U hu hp
  refine ⟨d, ?_⟩
  rcases le_or_gt τ |B.beta P h d true - B.beta P h d false| with hgap | hgap
  · exact .inl hgap
  right
  let old (c : Bool) := B.p ∈ B.A.act D (B.C ⟨r,h⟩ d c)
  let a (c : Bool) := B.p ∈ B.A.act U (B.C ⟨r,h⟩ d c)
  have hlo : τ ≤ 1/3 := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
    rw [hτ, div_le_iff₀ (by positivity)]
    linarith
  have hu' (c : Bool) (hc : old c) (ha : a c) : q + τ ≤ B.beta P h d c := by
    obtain ⟨x, hx, he, hbit⟩ := hs.old_branch hr h d c q hc
    have h' := hd x hx
    rw [abs_of_pos (sub_pos.mpr (hbit.mp ha))] at h'
    linarith
  have hv' (c : Bool) (hc : old c) (ha : ¬ a c) : B.beta P h d c + τ ≤ q := by
    obtain ⟨x, hx, he, hbit⟩ := hs.old_branch hr h d c q hc
    have hx' : B.freq P x ≤ q := not_lt.mp (fun hh => ha (hbit.mpr hh))
    have h' := hd x hx
    rw [abs_of_nonpos (sub_nonpos.mpr hx')] at h'
    linarith
  obtain ⟨c, hc, hchoice⟩ := fresh_choice old a (B.beta P h d) hlo hq hq' htest hu' hv' hgap
  have he : a c ↔ B.test P h d c (anchor k) :=
    rounded_fresh (B.freq P) q hc
  rw [he] at hchoice
  exact ⟨c, hc, hchoice⟩

end Cerny.Phase.Game
