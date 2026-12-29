module

public import Cerny.FanStar
public import Mathlib.Data.Fintype.EquivFin

/-!
# Case B, Part 5.4. Two anchored stars of bounded size

The density parameter r here is an integer upper bound on the
reciprocal density. It need not describe the density exactly.
-/

@[expose] public section
noncomputable section

namespace Cerny.Fan

variable {α σ : Type*} [Fintype σ] {A : DFA α σ} {a b x y : σ}
    {R : Finset σ} {s r L J d t g : ℕ}

open scoped Classical in
def onStar (A : DFA α σ) (a b : σ) (L : ℕ) (R : Finset σ) (x : σ) : Finset σ :=
  R.filter (· ∈ star A a b L x)

@[simp] theorem mem_onStar : y ∈ onStar A a b L R x ↔ y ∈ R ∧ y ∈ star A a b L x := by
  classical
  simp [onStar]

/-- B5.4.3. A star with s labels in R gives all s words simultaneously. -/
theorem fan_of_star (h : s ≤ (onStar A a b L R x).card) : A.FanAt a b R s L := by
  let S := onStar A a b L R x
  have hc : Fintype.card (Fin s) ≤ Fintype.card (↥S) := by simpa [S] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have he (i : Fin s) := mem_onStar.mp (f i).property
  choose w hw hx hy using fun i => mem_star.mp (he i).2
  refine ⟨x, w, hw, hx, fun i => (hy i).symm ▸ (he i).1, ?_⟩
  intro i j hij
  exact f.injective (Subtype.ext ((hy i).symm.trans (hij.trans (hy j))))

theorem star_count (A : DFA α σ) (a b : σ) (L : ℕ) (R : Finset σ) :
    (∑ x ∈ R, (star A b a L x).card) = ∑ y, (onStar A a b L R y).card := by
  classical
  calc
    _ = ∑ x ∈ R, ∑ y, if y ∈ star A b a L x then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      simp [star]
    _ = ∑ y, ∑ x ∈ R, if x ∈ star A a b L y then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      exact if_congr star_swap rfl rfl
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [onStar, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

theorem anchor_of_count (hr : Fintype.card σ ≤ R.card * r)
    (h : ∀ x, (onStar A a b L R x).card ≤ s) :
    ∃ x ∈ R, (star A b a L x).card ≤ r * s := by
  have hr' : 0 < R.card := Nat.pos_of_mul_pos_right (A.card_pos.trans_le hr)
  by_contra! hn
  have hl := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hr') hn
  rw [Finset.sum_const, smul_eq_mul, ← mul_assoc, star_count] at hl
  have hu : ∑ y, (onStar A a b L R y).card ≤ Fintype.card σ * s := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun y _ => h y)
  exact hl.not_ge (hu.trans (Nat.mul_le_mul_right s hr))

variable [DecidableEq σ]

/-- Route one root to the anchor while preserving every second
endpoint already in R. -/
theorem onStar_le_anchor (hc : A.StronglyConnected) (hp : A.Protected R (Fintype.card σ))
    (hl : J + Fintype.card σ ≤ L) (x y : σ) :
    (onStar A a b J R x).card ≤ (star A a b L y).card := by
  obtain ⟨v, he, hv⟩ := hc.short_route x y
  have hs : onStar A a b J R x ⊆ R := fun _ hu => (mem_onStar.mp hu).1
  have hinj := hp.restrict hs v (by omega)
  rw [← (A.card_act_eq_iff _ v).mpr hinj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨u, hu, rfl⟩ := A.mem_act.mp hz
  have hz' := star_append (mem_onStar.mp hu).2 (by omega : J + v.length ≤ L)
  rwa [he] at hz'

/-- B5.4.4. Failure to find a fan bounds one anchor in each orientation. -/
theorem anchors (hc : A.StronglyConnected) (hp : A.Protected R (Fintype.card σ))
    (hr : Fintype.card σ ≤ R.card * r)
    (hl : J + Fintype.card σ ≤ L) (hn : ¬ A.FanAt a b R s L) :
    ∃ x ∈ R, ∃ y ∈ R, (star A a b J x).card ≤ r * (r * s) ∧
      (star A b a J y).card ≤ r * s := by
  obtain ⟨y, hy, hv⟩ := anchor_of_count hr
    (fun x => le_of_not_ge (fun hg => hn (fan_of_star (x := x) hg)))
  obtain ⟨x, hx, hd⟩ := anchor_of_count hr
    (fun z => (onStar_le_anchor hc hp hl z y).trans hv)
  exact ⟨x, hx, y, hy, hd, (Finset.card_le_card (star_mono (by omega : J ≤ L))).trans hv⟩

theorem flat_step (f : ℕ → ℕ) (h : Monotone f) (hb : f (t + (d + 1) * g) ≤ d) :
    ∃ i ≤ d, f (t + i * g) = f (t + i * g + g) := by
  by_contra! hn
  have hlarge (i : ℕ) (hi : i ≤ d + 1) : i ≤ f (t + i * g) := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      have hs := (h (by omega : t + i * g ≤ t + i * g + g)).lt_of_ne (hn i (by omega))
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt hs)
  exact Nat.not_succ_le_self d ((hlarge _ le_rfl).trans hb)

/-- Small anchored star with a common interval of stability. -/
structure Stable (A : DFA α σ) (a b x : σ) (t g d : ℕ) : Prop where
  nonempty : (star A a b t x).Nonempty
  small : (star A a b t x).card ≤ d
  same : star A a b (t + g) x = star A a b t x

/-- B5.4.5. Both anchor stars stay fixed throughout one common interval. -/
theorem exists_stable (hc : A.StronglyConnected) (hp : A.Protected R (Fintype.card σ))
    (hr : Fintype.card σ ≤ R.card * r) (hd : r * (r * s) + r * s ≤ d)
    (hl : Fintype.card σ + (d + 1) * g + Fintype.card σ ≤ L)
    (hn : ¬ A.FanAt a b R s L) :
    ∃ x y t, Fintype.card σ ≤ t ∧ t + g ≤ L ∧
      Stable A a b x t g d ∧ Stable A b a y t g d := by
  obtain ⟨x, _, y, _, h₁, h₂⟩ := anchors hc hp hr hl hn
  let f (k : ℕ) := (star A a b k x).card + (star A b a k y).card
  have hf : Monotone f := fun _ _ h => Nat.add_le_add
    (Finset.card_le_card (star_mono h)) (Finset.card_le_card (star_mono h))
  have hu := (Nat.add_le_add h₁ h₂).trans hd
  obtain ⟨i, hi, he⟩ := flat_step f hf hu
  let t := Fintype.card σ + i * g
  have hn' : Fintype.card σ ≤ t := Nat.le_add_right _ _
  have ht : t + g ≤ Fintype.card σ + (d + 1) * g := by
    unfold t
    rw [Nat.succ_mul]
    have := Nat.mul_le_mul_right g hi
    omega
  have hsub₁ : star A a b t x ⊆ star A a b (t + g) x :=
    star_mono (Nat.le_add_right _ _)
  have hsub₂ : star A b a t y ⊆ star A b a (t + g) y :=
    star_mono (Nat.le_add_right _ _)
  have hb : f t ≤ d := (hf ((Nat.le_add_right _ _).trans ht)).trans hu
  change f t = f (t + g) at he
  unfold f at he hb
  have hc₁ := Finset.card_le_card hsub₁
  have hc₂ := Finset.card_le_card hsub₂
  exact ⟨x, y, t, hn', by omega, ⟨star_nonempty hc hn' _ _ _, by omega,
    (Finset.eq_of_subset_of_card_le hsub₁ (by omega)).symm⟩,
    ⟨star_nonempty hc hn' _ _ _, by omega,
      (Finset.eq_of_subset_of_card_le hsub₂ (by omega)).symm⟩⟩

end Cerny.Fan
