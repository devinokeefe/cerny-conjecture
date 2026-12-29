module

public import Cerny.FanPacket
public import Cerny.SelectorDouble

/-!
# Case B, Parts 5.5 and 5.7. Common presentations

The order of choices matters. First prepare a common packet and
root. The final test is an arbitrary word chosen afterwards, with
each resulting incidence still reversible by a packet.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] [DecidableEq σ]
    {A : DFA α σ} {a b x : σ} {t H u m n : ℕ} {S : Finset σ}

/-- B5.5.3. Process one reverse incidence at a time, retaining all the
earlier incidences by transporting their witnesses. -/
theorem Supply.prepare (h : Supply A b a t H u n)
    (hs : S ⊆ star A a b (t + u) x) (hl : u + S.card * u ≤ H) :
    ∃ w : List α, w.length ≤ S.card * u ∧
      ∀ y ∈ S, Reciprocal A a b (t + u + w.length) (2 * H - w.length)
        n (A.evalFrom x w) (A.evalFrom y w) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨[], Nat.zero_le _, by simp⟩
  | @insert y R hy ih =>
    rw [Finset.card_insert_of_notMem hy, Nat.succ_mul] at hl ⊢
    obtain ⟨h₁, h₂⟩ := Finset.insert_subset_iff.mp hs
    obtain ⟨w, hw, he⟩ := ih h₂ (by omega)
    have hmem := star_append h₁
      (by omega : t + u + w.length ≤ t + 2 * H)
    obtain ⟨v, hv, hr⟩ := h.activate (by omega) hmem
    refine ⟨w ++ v, by rw [List.length_append]; omega, ?_⟩
    intro z hz
    rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, List.length_append]
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hr.mono (by omega) (by omega)
    · exact (he z hz').move (by omega) (by omega)

/-- A packet with a common root, stable tests, and reverse witnesses. -/
structure Presentation (A : DFA α σ) (a b : σ) (t H m n : ℕ) (x : σ)
    (S : Finset σ) : Prop where
  size : S.card = m
  packets : ∀ v : List α, v.length ≤ 2 * Fintype.card σ →
    Packet A a b (t + 2 * H) H m (A.evalFrom x v) (A.act S v)
  reverse : ∀ v : List α, v.length ≤ 2 * Fintype.card σ →
    ∀ y ∈ A.act S v, Reciprocal A a b (t + 2 * H) H n (A.evalFrom x v) y

/-- B5.5.4. The same presentation works through every short test. -/
theorem exists_presentation (h : Supply A a b t H u m) (h' : Supply A b a t H u n)
    (hl : u + m * u + 2 * Fintype.card σ ≤ H) :
    ∃ x S, Presentation A a b t H m n x S := by
  obtain ⟨S, hs⟩ := h.packets A.start
  obtain ⟨w, hw, he⟩ := h'.prepare hs.targets (by rw [hs.size]; omega)
  rw [hs.size] at hw
  refine ⟨A.evalFrom A.start w, A.act S w, ?_, ?_, ?_⟩
  · exact ((A.card_act_eq_iff _ _).mpr (hs.safe w (by omega))).trans hs.size
  · intro v hv
    rw [← DFA.evalFrom_of_append, ← DFA.act_append]
    exact hs.move (by rw [List.length_append]; omega) (by rw [List.length_append]; omega)
  · intro v hv y hy
    obtain ⟨z, hz, rfl⟩ := A.mem_act.mp hy
    obtain ⟨e, he', rfl⟩ := A.mem_act.mp hz
    exact (he _ he').move (by omega) (by omega)

/-- The test cell contains at least one member of a packet. -/
def Hits (S C : Finset σ) : Prop := ∃ y ∈ C, y ∈ S

variable {Z : Finset σ}

omit [Fintype σ] in
theorem hit_sum (hp : A.Protected S H) (hc : Cell A H Z) :
    (∑ x ∈ Z, setRow S x) = flag (Hits S Z) := by
  by_cases hh : Hits S Z
  · rw [flag_of_true hh]
    obtain ⟨x, hx, hx'⟩ := hh
    have h₁ := Finset.single_le_sum (s := Z) (f := setRow S)
      (fun y _ => (setRow_unit S).nonneg y) hx
    rw [setRow, ite_eq_left hx'] at h₁
    exact (sum_protected hp hc).antisymm h₁
  · rw [flag_of_false hh]
    exact Finset.sum_eq_zero fun x hx => ite_eq_right fun hx' => hh ⟨x, hx, hx'⟩

omit [Fintype σ] in
theorem hit_sum_swap (hp : A.Protected S H) (hc : Cell A H Z) :
    (∑ x ∈ S, setRow Z x) = flag (Hits S Z) := by
  rw [← hit_sum hp hc]
  simp only [setRow, ← Finset.sum_filter]
  have he : S.filter (· ∈ Z) = Z.filter (· ∈ S) := by ext; simp [and_comm]
  rw [he]

/-- A root admitting at least one short presentation that hits the test. -/
def Reaches (A : DFA α σ) (x : σ) (S Z : Finset σ) (r : σ) : Prop :=
  ∃ v : List α, v.length ≤ 2 * Fintype.card σ ∧ A.evalFrom x v = r ∧ Hits (A.act S v) Z

theorem Presentation.avoid (p : Presentation A a b t H m n x S)
    (hf : Far A a b (t + 2 * H + H)) (hc : Cell A H Z)
    {r : σ} (hr : r ∈ Z) : ¬Reaches A x S Z r := by
  rintro ⟨v, hv, rfl, y, hy, hy'⟩
  have hh := star_far ((p.packets v hv).targets hy') hf le_rfl
  obtain ⟨w, hw, z, he⟩ := hc
  exact hh w hw ((he _ hr).trans (he _ hy).symm)

/-- B5.7.1. A hit and a miss of the very same nonempty coalescible set
occur at a common presentation root. -/
theorem Presentation.distinguish (p : Presentation A a b t H m n x S)
    (hf : Far A a b (t + 2 * H + H)) (hc : Cell A H Z)
    (hz : Z.Nonempty) (hm : 0 < m)
    (hconn : A.StronglyConnected) (hsync : A.Synchronizing) :
    ∃ w : List α, w.length ≤ 2 * Fintype.card σ ∧
      Reaches A x S Z (A.evalFrom x w) ∧ ¬Hits (A.act S w) Z := by
  by_contra hn
  let g := fun r => flag (Reaches A x S Z r)
  have he (v : List α) (hv : v.length < 2 * Fintype.card σ) :
      (∑ y ∈ S, setRow Z (A.evalFrom y v)) = g (A.evalFrom x v) := by
    have hp := p.packets v hv.le
    have hi := (A.card_act_eq_iff S v).mp (hp.size.trans p.size.symm)
    have hh : Hits (A.act S v) Z ↔ Reaches A x S Z (A.evalFrom x v) :=
      ⟨fun h => ⟨v, hv.le, rfl, h⟩,
        fun h => by_contra fun hm => hn ⟨v, hv.le, h, hm⟩⟩
    have hsum : (∑ y ∈ A.act S v, setRow Z y) =
        ∑ y ∈ S, setRow Z (A.evalFrom y v) := Finset.sum_image hi
    rw [← hsum, hit_sum_swap hp.safe hc, hh]
  obtain ⟨z, hz⟩ := hz
  obtain ⟨w, hw⟩ := hsync
  obtain ⟨u, hu⟩ := hconn (A.evalFrom A.start w) z
  have hconst (y : σ) : A.evalFrom y (w ++ u) = z := by
    rw [DFA.evalFrom_of_append, hw y A.start, hu]
  have htest := A.double_test S x (setRow Z) g he (w ++ u)
  simp only [hconst, setRow, ite_eq_left hz, Finset.sum_const, nsmul_eq_mul, mul_one,
    p.size, g, flag_of_false (p.avoid hf hc hz)] at htest
  exact (Nat.cast_pos.mpr hm : (0 : ℝ) < m).ne' htest

end Cerny.Fan
