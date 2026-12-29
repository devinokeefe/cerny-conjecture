module

public import Cerny.RecordsLaw
public import Cerny.CorrectionAssemble
public import Mathlib.Data.Fintype.Powerset

/-!
# Case B, Part 5.1. Coalescible sets and fractional packings

Empty sets are allowed in a fractional cover. This gives a single
sample type closed under deletion of arbitrary labels, including the
last one. Maximization over empty star supports is also allowed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {σ α : Type*} {A : DFA α σ} {C D X : Finset σ}
    {H L : ℕ} {c : ℝ} {m : σ → ℝ}

/-- A set coalesces in a single word, with a specified horizon. -/
def Cell (A : DFA α σ) (H : ℕ) (C : Finset σ) : Prop :=
  ∃ w : List α, w.length ≤ H ∧ ∃ y, ∀ x ∈ C, A.evalFrom x w = y

theorem Cell.sub (h : Cell A H C) (hd : D ⊆ C) : Cell A H D := by
  obtain ⟨w, hw, y, hy⟩ := h
  exact ⟨w, hw, y, fun x hx => hy x (hd hx)⟩

theorem Cell.mono (h : Cell A H C) (hl : H ≤ L) : Cell A L C := by
  obtain ⟨w, hw, y, hy⟩ := h
  exact ⟨w, hw.trans hl, y, hy⟩

theorem Cell.single (A : DFA α σ) (H : ℕ) (x : σ) : Cell A H {x} :=
  ⟨[], Nat.zero_le _, x, fun _ hx => Finset.mem_singleton.mp hx⟩

theorem Cell.empty (A : DFA α σ) (H : ℕ) : Cell A H ∅ :=
  (Cell.single A H A.start).sub (Finset.empty_subset _)

theorem Cell.prepend (h : Cell A H C) {v : List α}
    (hL : v.length + H ≤ L) (hv : ∀ x ∈ D, A.evalFrom x v ∈ C) : Cell A L D := by
  obtain ⟨w, hw, y, hy⟩ := h
  refine ⟨v ++ w, by rw [List.length_append]; omega, y, ?_⟩
  intro x hx
  rw [DFA.evalFrom_of_append]
  exact hy _ (hv _ hx)

/-- Laws on this type retain their coalescence certificates at zero weight. -/
def Boxes (A : DFA α σ) (H : ℕ) := {C : Finset σ // Cell A H C}

instance boxes_nonempty (A : DFA α σ) (H : ℕ) : Nonempty (Boxes A H) :=
  ⟨⟨∅, Cell.empty A H⟩⟩

instance boxes_fintype [Fintype σ] (A : DFA α σ) (H : ℕ) : Fintype (Boxes A H) := by
  classical
  unfold Boxes
  infer_instance

def Boxes.body (t : Boxes A H) : Finset σ := t.val
theorem Boxes.cell (t : Boxes A H) : Cell A H t.body := t.property

/-- Nonnegative weighted states, bounded on every cell through H. -/
structure Feasible (A : DFA α σ) (H : ℕ) (m : σ → ℝ) (c : ℝ := 1) : Prop where
  nonneg : ∀ x, 0 ≤ m x
  bound : ∀ C, Cell A H C → (∑ x ∈ C, m x) ≤ c

theorem Feasible.mono (h : Feasible A H m c) (hl : L ≤ H) :
    Feasible A L m c :=
  ⟨h.nonneg, fun C hc => h.bound C (hc.mono hl)⟩

theorem Feasible.point (h : Feasible A H m c) (x : σ) : m x ≤ c := by
  simpa using h.bound {x} (Cell.single A H x)

theorem Feasible.total_le [Fintype σ] (h : Feasible A H m c) :
    (∑ x, m x) ≤ Fintype.card σ * c := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun x _ => h.point x)

/-- Multiplying by a membership flag gives a restricted sum. -/
theorem sum_flag_mem [Fintype σ] (C : Finset σ) (m : σ → ℝ) :
    (∑ x, m x * flag (x ∈ C)) = ∑ x ∈ C, m x := by
  classical
  simp [flag, mul_ite]

variable [Fintype σ] [DecidableEq σ]

theorem push_on (A : DFA α σ) (v : List α) (m : σ → ℝ) (C : Finset σ) :
    (∑ x ∈ C, A.pushRow v m x) =
      ∑ x ∈ Finset.univ.filter (fun x => A.evalFrom x v ∈ C), m x := by
  rw [← sum_flag_mem, DFA.pushRow_pairing]
  simp only [flag, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]

theorem push_nonneg (A : DFA α σ) (v : List α) (hm : ∀ x, 0 ≤ m x) :
    ∀ x, 0 ≤ A.pushRow v m x := by
  intro x
  rw [DFA.pushRow_apply]
  exact Finset.sum_nonneg fun y _ => by split <;> simp [hm]

/-- B5.1.1. Transporting a packing spends the length of the common word. -/
theorem Feasible.push (h : Feasible A H m c) {v : List α} (hv : v.length + L ≤ H) :
    Feasible A L (A.pushRow v m) c := by
  refine ⟨push_nonneg A v h.nonneg, fun C hc => ?_⟩
  rw [push_on]
  exact h.bound _ (hc.prepend hv (fun _ hx => (Finset.mem_filter.mp hx).2))

omit [Fintype σ] in
theorem sum_protected (hp : A.Protected X H) (hc : Cell A H C) :
    (∑ x ∈ C, setRow X x) ≤ 1 := by
  obtain ⟨w, hw, y, hy⟩ := hc
  have hs : (C.filter (· ∈ X)).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx z hz
    have h₁ := Finset.mem_filter.mp hx
    have h₂ := Finset.mem_filter.mp hz
    exact hp w hw h₁.2 h₂.2 ((hy x h₁.1).trans (hy z h₂.1).symm)
  simp only [setRow, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hs

omit [Fintype σ] in
/-- B5.1.2. The protected set supplies a feasible row of its full size. -/
theorem protected_feasible (hp : A.Protected X H) : Feasible A H (setRow X) :=
  ⟨(setRow_unit X).nonneg, fun _ hc => sum_protected hp hc⟩

end Cerny.Fan
