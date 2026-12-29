module

public import Cerny.PhaseDiffuseCuts

/-!
# G8. A single exact probe for separating matrix rows

A probe carries a column, its antecedent under the permutation, and
one of the finite threshold indices. The same threshold is applied to
the original and predicted responses.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset

variable {n : ℕ} {S : Finset ℝ} {r : ℝ}

abbrev Probe (n : ℕ) (S : Finset ℝ) := (Fin n × Fin n) × ↥S

def actual (M : Fin n → Fin n → ℝ) (t : Probe n S) (x : Fin n) : Prop :=
  t.2.val ≤ M x t.1.1

def predicted (M : Fin n → Fin n → ℝ) (t : Probe n S) (x : Fin n) : Prop :=
  t.2.val ≤ M x t.1.2

def mistakes (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n)) (t : Probe n S) : ℝ :=
  ∑ x, flag (actual M t (π x) ≠ predicted M t x)

def levels (M : Fin n → Fin n → ℝ) (r : ℝ) :=
  insert r (univ.image (fun i : Fin n × Fin n => M i.1 i.2))

theorem levels_size (M : Fin n → Fin n → ℝ) (r : ℝ) :
    (levels M r).card ≤ n^2 + 1 := by
  exact (card_insert_le _ _).trans (Nat.add_le_add
    (card_image_le.trans (by simp [sq])) le_rfl)

theorem probe_law (M : Fin n → Fin n → ℝ) (π : Equiv.Perm (Fin n))
    (hn : 0 < n) (hr : 0 < r) (h₀ : ∀ x y, 0 ≤ M x y) (hu : ∀ x y, M x y ≤ r) :
    ∃ p : FiniteLaw (Probe n (levels M r)),
      (∀ x y, p.prob (fun t => actual M t x ≠ actual M t y) = rowDist M x y / (n*r)) ∧
      p.mean (mistakes M π) = dist M (twist M π) / (n*r) := by
  let T := levels M r
  have ht (x y : Fin n) : M x y ∈ T :=
    mem_insert_of_mem (mem_image.mpr ⟨(x,y), mem_univ _, rfl⟩)
  have hb (x : ℝ) (hx : x ∈ T) : 0 ≤ x ∧ x ≤ r := by
    rcases mem_insert.mp hx with h|h
    · exact h.symm ▸ ⟨hr.le, le_rfl⟩
    obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact ⟨h₀ _ _, hu _ _⟩
  obtain ⟨q, hq⟩ := Cuts.law hr T (fun x hx => (hb x hx).1)
    (mem_insert_self ..) (fun x hx => (hb x hx).2)
  have hne : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  let d := FiniteLaw.uniformOn univ hne
  let p := (d.prod q).transport (fun i => ((π i.1, i.1), i.2))
  have hmean (f g : Fin n → ℝ) (hf : ∀ i, f i ∈ T) (hg : ∀ i, g i ∈ T) :
      p.prob (fun t => (t.2.val ≤ f t.1.2) ≠ (t.2.val ≤ g t.1.2)) =
        (∑ i, |f i - g i|) / (n * r) := by
    rw [FiniteLaw.prob, show p = (d.prod q).transport (fun i => ((π i.1, i.1), i.2)) from rfl,
      FiniteLaw.mean_transport, FiniteLaw.mean_prod]
    change d.mean (fun i => q.prob (fun x => (x.val ≤ f i) ≠ (x.val ≤ g i))) = _
    simp_rw [fun i => Cuts.mismatch q hq (hf i) (hg i)]
    unfold d
    rw [FiniteLaw.mean_uniformOn, card_univ, Fintype.card_fin, ← sum_div]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  refine ⟨p, ?_, ?_⟩
  · intro x y
    have hh := hmean (fun i => M x (π i)) (fun i => M y (π i))
      (fun _ => ht _ _) (fun _ => ht _ _)
    rw [Equiv.sum_comp π (fun i => |M x i - M y i|)] at hh
    rw [FiniteLaw.prob] at hh ⊢
    simp only [actual, p, FiniteLaw.mean_transport] at hh ⊢
    exact hh
  unfold mistakes
  rw [p.mean_sum univ (fun x t => flag (actual M t (π x) ≠ predicted M t x)),
    dist, sum_div]
  unfold twist
  apply sum_congr rfl
  intro x _
  have hh := hmean (fun i => M (π x) (π i)) (fun i => M x i)
    (fun _ => ht _ _) (fun _ => ht _ _)
  simp only [FiniteLaw.prob, p, actual, predicted, FiniteLaw.mean_transport,
    abs_sub_comm (M x _)] at hh ⊢
  exact hh

end Cerny.Diffuse
