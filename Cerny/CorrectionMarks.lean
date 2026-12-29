module

public import Cerny.CorrectionChoice

/-!
# Case B, §8.1. Returning all surviving marks to one visible set

The first exceptional set is chosen before the surviving mask. The second
one also avoids all labels outside the retained set. The ambient loss bound
is measured separately from the code dimension.
-/

@[expose] public section
noncomputable section

namespace Cerny

open Module

variable {σ α : Type*} [Fintype σ] [DecidableEq σ]
    {X Y : Finset σ} {valid : (σ → ℝ) → Prop} {M D : ℕ}
    {err : (σ → ℝ) → σ → ℝ} {V : Submodule ℝ (σ → ℝ)}
    {A : DFA α σ} {w : List α}

/-- Exceptional count for a word losing at most D labels, before accounting
for an excluded part of the target chart. -/
def transportCost (D d M : ℕ) : ℕ := 4 * D + (2 * d) * (2 * M)

/-- A common exceptional set controls the transfer for every eligible row. -/
def TransferAway (A : DFA α σ) (X Y : Finset σ) (valid : (σ → ℝ) → Prop)
    (err : (σ → ℝ) → σ → ℝ) (w : List α) (I : Finset σ) : Prop :=
  ∀ x ∈ X, x ∉ I →
    UniqueOrigin X (fun y => A.evalFrom y w) x ∧ A.evalFrom x w ∈ Y ∧
    ∀ S, valid S → valid (A.pushRow w S) →
      err (A.pushRow w S) (A.evalFrom x w) = err S x

/-- B8.1.16. The same exceptional set may exclude outputs outside Y. -/
theorem IntegralCode.transferAway (h : IntegralCode X valid M err V)
    (Y : Finset σ) (hX : A.act X w ⊆ X)
    (hl : X.card - (A.act X w).card ≤ D) :
    ∃ I : Finset σ, I.card ≤ transportCost D (finrank ℝ V) M + (X \ Y).card ∧
      TransferAway A X Y valid err w I := by
  obtain ⟨I, hi, hi'⟩ := h.transport A w
  obtain ⟨J, hj, hj'⟩ := remove_bad_origins X (X \ Y) (fun y => A.evalFrom y w)
  refine ⟨I ∪ J, ?_, ?_⟩
  · apply (Finset.card_union_le _ _).trans
    change J.card ≤ 2 * (X.card - (A.act X w).card) + (X \ Y).card at hj
    unfold transportCost
    omega
  · intro x hx hn
    obtain ⟨hu, htrans⟩ := hi' x hx (fun hmem => hn (Finset.mem_union_left _ hmem))
    have hmiss := (hj' x hx (fun hmem => hn (Finset.mem_union_right _ hmem))).2
    have hinto := hX (A.mem_act.mpr ⟨x, hx, rfl⟩)
    exact ⟨hu, Classical.byContradiction fun hny =>
      hmiss (Finset.mem_sdiff.mpr ⟨hinto, hny⟩), htrans⟩

omit [Fintype σ] in
theorem restrictRow_mem {a : σ → ℝ} {x : σ} (h : restrictRow Y a x ≠ 0) : x ∈ Y := by
  by_contra hx
  simp [restrictRow, hx] at h

/-- First draw data for one code. -/
structure PreparedReturn {Ω : Type*} [Fintype Ω] (A : DFA α σ) (X Y : Finset σ)
    (valid : (σ → ℝ) → Prop) (err : (σ → ℝ) → σ → ℝ)
    (p : FiniteLaw Ω) (C : Ω → List α) (δ : ℝ) (I : Ω → Finset σ) : Prop where
  transfer : ∀ i, TransferAway A X X valid err (C i) (I i)
  good : ∀ x ∈ Y, p.prob (fun i => x ∈ I i) ≤ δ

variable {Ω : Type*} [Fintype Ω]

/-- B8.1.17. The set Y is fixed independently of all later choices of mask,
intermediate command, and short shift. -/
theorem IntegralCode.prepare (h : IntegralCode X valid M err V)
    (Y₀ : Finset σ) (p : FiniteLaw Ω) (C : Ω → List α) (δ : ℝ)
    (hX : ∀ i, A.act X (C i) ⊆ X)
    (hl : ∀ i, X.card - (A.act X (C i)).card ≤ D) :
    ∃ (Y : Finset σ) (I : Ω → Finset σ), Y ⊆ Y₀ ∧
      (Y₀.card - (Y.card : ℝ)) * δ ≤ transportCost D (finrank ℝ V) M ∧
      PreparedReturn A X Y valid err p C δ I := by
  choose I hI hT using fun i => h.transferAway X (hX i) (hl i)
  have hc (i : Ω) : (I i).card ≤ transportCost D (finrank ℝ V) M := by
    simpa using hI i
  obtain ⟨Y, hY, hcard, hgood⟩ := trim_origins p Y₀ I hc δ
  exact ⟨Y, I, hY, hcard, hT, hgood⟩

/-- B8.1.18. On a safe first draw the restricted error is exactly the transported
restricted error, and its score is unchanged. -/
theorem first_draw_equal (h : IntegralCode X valid M err V)
    (S : σ → ℝ) (hs : valid S) (hs' : valid (A.pushRow w S)) (Y : Finset σ)
    {I : Finset σ} (hi : TransferAway A X X valid err w I)
    (hstay : ∀ x ∈ rowSupport (restrictRow Y (err S)), x ∉ I ∧ A.evalFrom x w ∈ Y)
    (hscore : score (restrictRow Y (err (A.pushRow w S))) ≤ score (restrictRow Y (err S))) :
    restrictRow Y (err (A.pushRow w S)) = A.pushRow w (restrictRow Y (err S)) ∧
      score (restrictRow Y (err (A.pushRow w S))) = score (restrictRow Y (err S)) := by
  have hX := (h.restrict Y).support S hs
  apply push_eq_of_maximal A w hX hscore
  intro x hx
  obtain ⟨hn, hY⟩ := hstay x hx
  obtain ⟨hu, _, ht⟩ := hi x (hX hx) hn
  have hxy := restrictRow_mem (mem_rowSupport.mp hx)
  exact ⟨hu, by simp only [restrictRow, ite_eq_left hY, ite_eq_left hxy, ht S hs hs']⟩

/-- B8.3.17. At a surviving intermediate mark, transfer through the combined
return suffices for a pointwise reading at the unshifted word. -/
theorem second_draw_equal (h : IntegralCode X valid M err V)
    (S : σ → ℝ) (hs : valid S) (v b : List α)
    (hs' : valid (A.pushRow (v ++ b) S))
    {I : Finset σ} (hi : TransferAway A X Y valid err (v ++ b) I)
    (hstay : ∀ x ∈ rowSupport (restrictRow Y (err S)),
      UniqueOrigin X (fun y => A.evalFrom y v) x ∧ x ∉ I)
    {q : σ} (hq : A.pushRow v (restrictRow Y (err S)) q ≠ 0) :
    restrictRow Y (err (A.pushRow (v ++ b) S)) (A.evalFrom q b) =
      A.pushRow v (restrictRow Y (err S)) q := by
  obtain ⟨x, hx, rfl⟩ := A.mem_act.mp
    (pushRow_support (A := A) v (Finset.Subset.refl _) (mem_rowSupport.mpr hq))
  have hX := (h.restrict Y).support S hs
  obtain ⟨hu, hn⟩ := hstay x hx
  obtain ⟨_, hY, ht⟩ := hi x (hX hx) hn
  rw [pushRow_at_unique hX hu, ← DFA.evalFrom_of_append]
  have hxy := restrictRow_mem (mem_rowSupport.mp hx)
  simp only [restrictRow, ite_eq_left hY, ite_eq_left hxy, ht S hs hs']

end Cerny

