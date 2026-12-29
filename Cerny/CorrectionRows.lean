module

public import Cerny.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Tactic.Linarith

/-!
# Case B, §8.4. Linear extension of one row

The transition sends a row to its sum on each fibre. All rows are real,
including signed corrections. The generating set in B8.4.7 is chosen before
any suffix is sampled.
-/

@[expose] public section

noncomputable section

open Module

namespace DFA

universe u v
variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

/-- Push a real row through the deterministic transition of a word. -/
def pushRow (w : List α) : (σ → ℝ) →ₗ[ℝ] (σ → ℝ) where
  toFun r y := ∑ x, if A.evalFrom x w = y then r x else 0
  map_add' r s := by
    funext y
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp
  map_smul' c r := by
    funext y
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by split <;> simp

theorem pushRow_apply (w : List α) (r : σ → ℝ) (y : σ) :
    A.pushRow w r y = ∑ x, if A.evalFrom x w = y then r x else 0 := rfl

/-- B8.4.1. Pair a pushed row with any real column. -/
theorem pushRow_pairing (w : List α) (r f : σ → ℝ) :
    (∑ y, A.pushRow w r y * f y) = ∑ x, r x * f (A.evalFrom x w) := by
  simp only [pushRow_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

@[simp] theorem pushRow_sum (w : List α) (r : σ → ℝ) :
    (∑ y, A.pushRow w r y) = ∑ x, r x := by
  simpa using A.pushRow_pairing w r (fun _ => 1)

@[simp] theorem pushRow_nil (r : σ → ℝ) : A.pushRow [] r = r := by
  funext y
  rw [pushRow_apply, Finset.sum_eq_single y]
  · simp
  · intro z _ h
    simp [h]
  · simp

/-- B8.4.2. Words act from left to right. -/
theorem pushRow_append (w v : List α) (r : σ → ℝ) :
    A.pushRow (w ++ v) r = A.pushRow v (A.pushRow w r) := by
  funext z
  simpa [pushRow_apply, evalFrom_of_append, mul_ite] using
    (A.pushRow_pairing w r (fun y => if A.evalFrom y v = z then 1 else 0)).symm

@[simp] theorem pushRow_single (w : List α) (x : σ) (c : ℝ) :
    A.pushRow w (Pi.single x c) = Pi.single (A.evalFrom x w) c := by
  funext y
  rw [pushRow_apply, Finset.sum_eq_single x]
  · simp [Pi.single_apply, eq_comm]
  · intro z _ h
    simp [h]
  · simp

/-- B8.4.3. Each occupied state gives an independent coordinate in the range. -/
theorem rank_le_finrank_pushRow (w : List α) :
    A.rank w ≤ finrank ℝ (A.pushRow w).range := by
  let c : ↥(A.fullImage w) → σ := Subtype.val
  have hc : Function.Injective c := Subtype.val_injective
  have h := (Pi.basisFun ℝ σ).linearIndependent.comp c hc
  have hs : Submodule.span ℝ (Set.range ((Pi.basisFun ℝ σ) ∘ c)) ≤
      (A.pushRow w).range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := A.mem_fullImage.mp y.property
    exact ⟨Pi.single x 1, by simp [hx, c]⟩
  have hdim := Submodule.finrank_mono hs
  rw [finrank_span_eq_card h, Fintype.card_coe] at hdim
  exact hdim

/-- The orbit through words of length strictly below t. -/
def shortRows (b : σ → ℝ) (t : ℕ) : Set (σ → ℝ) :=
  {v | ∃ u : List α, u.length < t ∧ A.pushRow u b = v}

def shortSpan (b : σ → ℝ) (t : ℕ) : Submodule ℝ (σ → ℝ) :=
  Submodule.span ℝ (A.shortRows b t)

theorem mem_shortSpan (b : σ → ℝ) {t : ℕ} (u : List α) (h : u.length < t) :
    A.pushRow u b ∈ A.shortSpan b t :=
  Submodule.subset_span (s := A.shortRows b t) ⟨u, h, rfl⟩

theorem shortSpan_mono (b : σ → ℝ) : Monotone (A.shortSpan b) := by
  intro s t h
  apply Submodule.span_mono
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw.trans_le h, rfl⟩

/-- B8.4.4. A subspace containing the whole orbit of a nonzero-total row is full. -/
theorem top_of_orbit (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {b : σ → ℝ} (hb : (∑ x, b x) ≠ 0) {V : Submodule ℝ (σ → ℝ)}
    (hv : ∀ u, A.pushRow u b ∈ V) : V = ⊤ := by
  obtain ⟨w, hw⟩ := hs
  apply top_unique
  rw [← (Pi.basisFun ℝ σ).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨y, rfl⟩
  obtain ⟨v, hvy⟩ := hc (A.evalFrom A.start w) y
  have hconst : ∀ x, A.evalFrom x (w ++ v) = y := by
    intro x
    rw [evalFrom_of_append, hw x A.start, hvy]
  have hrow : (∑ x, b x)⁻¹ • A.pushRow (w ++ v) b = Pi.basisFun ℝ σ y := by
    funext z
    by_cases hz : y = z
    · subst z
      simp [pushRow_apply, hconst, hb]
    · simp [pushRow_apply, hconst, hz, Ne.symm hz]
  rw [← hrow]
  exact V.smul_mem _ (hv _)

/-- B8.4.5. Stabilization at any one length already implies full span. -/
theorem shortSpan_top_of_step (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {b : σ → ℝ} (hb : (∑ x, b x) ≠ 0) {t : ℕ}
    (heq : A.shortSpan b (t+1) ≤ A.shortSpan b t) : A.shortSpan b t = ⊤ := by
  have hstable (a : α) :
      A.shortSpan b t ≤ (A.shortSpan b t).comap (A.pushRow [a]) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    change A.pushRow [a] (A.pushRow w b) ∈ A.shortSpan b t
    rw [← pushRow_append]
    exact heq (A.mem_shortSpan b _ (by simpa using hw))
  apply A.top_of_orbit hc hs hb
  intro u
  induction u using List.reverseRecOn with
  | nil => exact heq (A.mem_shortSpan b _ (by simp))
  | append_singleton w a ih =>
    rw [pushRow_append]
    exact hstable a ih

/-- B8.4.6. The short orbit of one signed row spans every state direction. -/
theorem shortSpan_top (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {b : σ → ℝ} (hb : (∑ x, b x) ≠ 0) :
    A.shortSpan b (Fintype.card σ) = ⊤ := by
  have hg (t : ℕ) (h : A.shortSpan b t ≠ ⊤) : t ≤ finrank ℝ (A.shortSpan b t) := by
    induction t with
    | zero => exact Nat.zero_le _
    | succ t ih =>
      have hmono := A.shortSpan_mono b (Nat.le_succ t)
      have hn : A.shortSpan b t ≠ ⊤ := fun he => h (top_unique (he ▸ hmono))
      have hlt : A.shortSpan b t < A.shortSpan b (t+1) :=
        lt_of_le_not_ge hmono fun hrev => hn (A.shortSpan_top_of_step hc hs hb hrev)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn)
          (Submodule.finrank_lt_finrank_of_lt hlt))
  by_contra hn
  have h := Submodule.finrank_lt hn
  rw [finrank_pi] at h
  exact (not_lt_of_ge (hg _ hn)) h

/-- B8.4.7. A finite spanning family selected independently of all suffixes. -/
theorem shortSpan_generators (hc : A.StronglyConnected) (hs : A.Synchronizing)
    {b : σ → ℝ} (hb : (∑ x, b x) ≠ 0) :
    ∃ s : Finset (σ → ℝ), s.card = Fintype.card σ ∧
      Submodule.span ℝ (s : Set (σ → ℝ)) = ⊤ ∧
      ∀ v ∈ s, ∃ u : List α, u.length < Fintype.card σ ∧ A.pushRow u b = v := by
  obtain ⟨s, hsub, hcard, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn
      ℝ (A.shortRows b (Fintype.card σ))
  have ht : Submodule.span ℝ (A.shortRows b (Fintype.card σ)) = ⊤ :=
    A.shortSpan_top hc hs hb
  rw [ht, finrank_top, finrank_pi] at hcard
  exact ⟨s, hcard, hspan.trans ht, fun _ hv => hsub hv⟩

end DFA

