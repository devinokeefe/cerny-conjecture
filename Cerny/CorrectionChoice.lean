module

public import Cerny.FiniteLaw
public import Cerny.CorrectionTransport

/-!
# Case B, §§8.1 and 8.3. Fixing the first draw

The second law remains independent of the selected first draw. Only a
fixed intermediate command is used in this selection.
-/

@[expose] public section
noncomputable section

namespace Cerny

variable {σ Ω Λ : Type*} [Fintype Ω] [Fintype Λ]

/-- B8.1.14. Sum the individual failure probabilities on a subset of labels. -/
theorem sum_prob_mem_le (p : FiniteLaw Ω) (X : Finset σ) (I : Ω → Finset σ)
    {d : ℕ} (hI : ∀ i, (I i).card ≤ d) :
    ∑ x ∈ X, p.prob (fun i => x ∈ I i) ≤ (d : ℝ) := by
  classical
  unfold FiniteLaw.prob
  rw [← p.mean_sum]
  apply p.mean_le
  intro i
  have heq : ∀ x, flag (x ∈ I i) = if x ∈ I i then (1 : ℝ) else 0 := by
    intro x
    by_cases h : x ∈ I i <;> simp [h]
  simp only [heq, Finset.sum_boole]
  exact_mod_cast (Finset.card_le_card
    (show X.filter (fun x => x ∈ I i) ⊆ I i from fun _ h => (Finset.mem_filter.mp h).2)).trans
      (hI i)

/-- B8.1.15. Trim a fixed set to control failure of a random return at every
remaining position. No dependence on any mask is allowed. -/
theorem trim_origins (p : FiniteLaw Ω) (Y₀ : Finset σ) (I : Ω → Finset σ)
    {d : ℕ} (hI : ∀ i, (I i).card ≤ d) (δ : ℝ) :
    ∃ Y : Finset σ, Y ⊆ Y₀ ∧
      (Y₀.card - (Y.card : ℝ)) * δ ≤ d ∧
      ∀ x ∈ Y, p.prob (fun i => x ∈ I i) ≤ δ := by
  classical
  let Y := Y₀.filter (fun x => p.prob (fun i => x ∈ I i) ≤ δ)
  have hy : Y ⊆ Y₀ := Finset.filter_subset _ _
  refine ⟨Y, hy, ?_, fun x hx => (Finset.mem_filter.mp hx).2⟩
  calc
    _ = ∑ _x ∈ Y₀ \ Y, δ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hy,
        Nat.cast_sub (Finset.card_le_card hy)]
    _ ≤ ∑ x ∈ Y₀ \ Y, p.prob (fun i => x ∈ I i) := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hx₀, hn⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨hx₀, h.le⟩)
    _ ≤ d := sum_prob_mem_le p _ I hI

/-- A uniform upper bound on the one-point conditional mass. -/
def AtomBound (p : FiniteLaw Ω) (g : Ω → σ → σ) (a : ℝ) : Prop :=
  ∀ x y, p.prob (fun i => g i x = y) ≤ a

theorem AtomBound.hit {p : FiniteLaw Ω} {g : Ω → σ → σ} {a : ℝ}
    (h : AtomBound p g a) (x : σ) (T : Finset σ) :
    p.prob (fun i => g i x ∈ T) ≤ T.card * a := by
  calc
    _ ≤ p.prob (fun i => ∃ y ∈ T, g i x = y) :=
      p.prob_mono fun _ hx => ⟨_, hx, rfl⟩
    _ ≤ ∑ y ∈ T, p.prob (fun i => g i x = y) :=
      p.prob_exists_le_sum T (fun y i => g i x = y)
    _ ≤ ∑ _y ∈ T, a := Finset.sum_le_sum fun y _ => h x y
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- All marked positions avoid their first forbidden set and land away from
a common set of problematic origins. -/
def SafeDraw (D : Finset σ) (I : Ω → Finset σ) (J : Finset σ)
    (g : Ω → σ → σ) (i : Ω) : Prop :=
  ∀ x ∈ D, x ∉ I i ∧ g i x ∉ J

theorem prob_unsafe_le {p : FiniteLaw Ω} {g : Ω → σ → σ} {a : ℝ}
    (d : AtomBound p g a) (D : Finset σ) (I : Ω → Finset σ) (J : Finset σ)
    {δ : ℝ} (hI : ∀ x ∈ D, p.prob (fun i => x ∈ I i) ≤ δ) :
    p.prob (fun i => ¬SafeDraw D I J g i) ≤ D.card * (δ + J.card * a) := by
  classical
  let P := fun x i => x ∈ I i ∨ g i x ∈ J
  have hsub (i : Ω) (h : ¬SafeDraw D I J g i) : ∃ x ∈ D, P x i := by
    by_contra hn
    exact h fun x hx => ⟨fun h1 => hn ⟨x, hx, Or.inl h1⟩, fun h2 => hn ⟨x, hx, Or.inr h2⟩⟩
  calc
    _ ≤ ∑ x ∈ D, p.prob (P x) :=
      (p.prob_mono hsub).trans (p.prob_exists_le_sum D P)
    _ ≤ ∑ _x ∈ D, (δ + J.card * a) := by
      exact Finset.sum_le_sum fun x hx =>
        (p.prob_or_le (fun i => x ∈ I i) (fun i => g i x ∈ J)).trans
          (add_le_add (hI x hx) (d.hit x J))
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- A single second draw is bad if it hits an image of any old mark. -/
def BadSecond (D : Finset σ) (K : Λ → Finset σ)
    (g : Ω → σ → σ) (i : Ω) (j : Λ) : Prop :=
  ∃ x ∈ D, g i x ∈ K j

/-- B8.3.16. A first draw with all designated marks safe and a small conditional
chance of hitting the second exceptional set. Only the fixed pair of laws is used. -/
theorem choose_safe_draw {p : FiniteLaw Ω} {g : Ω → σ → σ} {a : ℝ}
    (d : AtomBound p g a) (ha : 0 ≤ a)
    (D : Finset σ) (I : Ω → Finset σ) (J : Finset σ)
    {δ : ℝ} (hI : ∀ x ∈ D, p.prob (fun i => x ∈ I i) ≤ δ)
    (q : FiniteLaw Λ) (K : Λ → Finset σ) {k : ℕ} (hK : ∀ j, (K j).card ≤ k)
    {τ : ℝ} (hτ : 0 ≤ τ)
    (hgap : D.card * (k * a) < (1 - D.card * (δ + J.card * a)) * τ) :
    ∃ i, SafeDraw D I J g i ∧ q.prob (BadSecond D K g i) < τ := by
  apply p.exists_good_of_mean_lt (fun i => q.prob_nonneg _)
  have hprob := prob_unsafe_le d D I J hI
  rw [p.prob_not] at hprob
  have hlo : 1 - D.card * (δ + J.card * a) ≤ p.prob (SafeDraw D I J g) := by linarith
  refine lt_of_le_of_lt ?_ (hgap.trans_le (mul_le_mul_of_nonneg_right hlo hτ))
  unfold FiniteLaw.prob
  rw [p.mean_comm]
  apply q.mean_le
  intro j
  change p.prob (fun i => ∃ x ∈ D, g i x ∈ K j) ≤ _
  calc
    _ ≤ ∑ x ∈ D, p.prob (fun i => g i x ∈ K j) :=
      p.prob_exists_le_sum D (fun x i => g i x ∈ K j)
    _ ≤ ∑ _x ∈ D, k * a := Finset.sum_le_sum fun x _ =>
      (d.hit x (K j)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hK j)) ha)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end Cerny

