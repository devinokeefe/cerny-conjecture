module

public import Cerny.PulseEntropy

/-!
# Ordered return counts. Sparse discrepancy over one fixed suffix
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Real Finset

variable {n : ℕ} {Ω κ : Type*} [Fintype Ω] [Fintype κ]

def edit (Y : Finset (Fin n)) (f g : Fin n → Fin n) (x : Fin n) : Fin (2*n+1) :=
  if x ∈ Y ∧ f x ≠ g x then ⟨(f x).val + 1, by omega⟩ else 0

theorem edit_decodes (Y : Finset (Fin n)) (f g u : Fin n → Fin n)
    (he : edit Y f u = edit Y g u) (x : Fin n) (hx : x ∈ Y) : f x = g x := by
  have h := congrArg Fin.val (congrFun he x)
  simp only [edit, hx, true_and, apply_ite Fin.val, Fin.val_zero] at h
  split_ifs at h <;> omega

theorem edit_count (Y : Finset (Fin n)) (f g : Fin n → Fin n) :
    ∑ x, flag (edit Y f g x ≠ 0) =
      ((Y.filter (fun x => f x ≠ g x)).card : ℝ) := by
  have he (x : Fin n) : edit Y f g x ≠ 0 ↔ x ∈ Y.filter fun y => f y ≠ g y := by
    rw [edit, mem_filter]
    split
    · exact iff_of_true (fun h => by have := congrArg Fin.val h; simp at this) ‹_›
    · simp_all
  simp_rw [he]
  let s := Y.filter fun x => f x ≠ g x
  change ∑ x, flag (x ∈ s) = (s.card:ℝ)
  have hs (x : Fin n) : flag (x ∈ s) = if x ∈ s then 1 else 0 := by
    by_cases h : x ∈ s <;> simp [h]
  simp_rw [hs]
  rw [← sum_filter]
  simp

theorem image_cost [Nonempty κ] (hn : 0 < n) (Y : Finset (Fin n)) (d : FiniteLaw Ω)
    (a : Ω → κ) (f g : Ω → Fin n → Fin n)
    (hg : ∀ i j, a i = a j → g i = g j) :
    (d.transport (fun i (x : ↥Y) => f i x.val)).entropy ≤
      1 + 2 * log (4*n : ℝ) * d.mean (fun i =>
        ((Y.filter fun x => f i x ≠ g i x).card:ℝ)) + log (Fintype.card κ) := by
  let e := fun i => edit Y (f i) (g i)
  have he (i j : Ω) (ha : a i = a j) (h : e i = e j) :
      (fun x : ↥Y => f i x.val) = (fun x : ↥Y => f j x.val) := by
    funext x
    unfold e at h
    rw [hg _ _ ha] at h
    exact edit_decodes Y _ _ _ h _ x.property
  let _ : Fintype (Fin n → Fin (2*n+1)) :=
    @Pi.instFintype (Fin n) (fun _ => Fin (2*n+1)) (fun a b => Classical.propDecidable (a=b))
      (Fin.fintype n) (fun _ => Fin.fintype (2*n+1))
  apply (decode_entropy d a e _ he).trans
  apply add_le_add _ le_rfl
  apply (Rowan.array_entropy d hn 0 e (Fintype.card_fin n).le).trans_eq
  unfold FiniteLaw.prob
  rw [← d.mean_sum univ (fun x i => flag (e i x ≠ 0))]
  simp_rw [e, edit_count]

end Cerny.Pulse
