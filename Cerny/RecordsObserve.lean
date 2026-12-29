module

public import Cerny.RecordsTrajectory
public import Cerny.RecordsPathLoss
public import Cerny.RecordsAppendLoss

/-!
# S2. The observed random image and its floor

A uniform suffix of one common path is independent of the image T
and of the fresh mixer. The same suffix law supplies the occupancy,
coverage, and rank estimates for every permitted command.
-/

@[expose] public section

noncomputable section

namespace Cerny.Scale.FullInput

open Cerny.Chart Cerny.Stat

universe u

variable {n H b d d₀ K ℓ E L : ℕ} {ι : Type u} {Ω Λ Ξ : Type}
    [Fintype Ω] [Fintype Λ] [Fintype Ξ]
    {A : DFA ι (Fin n)} {B h : List ι} {p α δ τ : ℝ}
    {t : FiniteLaw Ω} {T : Ω → Finset (Fin n)} {a : FiniteLaw Ξ}
    {W : Ξ → List ι} (f : FullInput A B H b d d₀ α δ a W)

include f

theorem observe_suffix (z : AppendLoss A B b d p t T a W) (hp : 0 ≤ p)
    (e : FiniteLaw Λ) (S : Λ → List ι)
    (hh : h.length + B.length ≤ L) (hL : L ≤ 2 * H)
    (hret : A.fullImage h ⊆ A.fullImage B)
    (hs : ∀ j, (S j).length ≤ L)
    (hx : ∀ j, A.fullImage h ⊆ A.act (A.fullImage B) (S j))
    (hcost : ∀ i : Ξ × Λ, ((W i.1 ++ B) ++ S i.2).length ≤ L)
    (hlower : ∀ y ∈ A.fullImage h, 1 - τ ≤ meanCounts A (A.fullImage B)
      (a.prod e) (fun i => (W i.1 ++ B) ++ S i.2) y)
    (hmiss : ∀ i : Ξ × Λ,
      (A.fullImage h \ A.act (A.fullImage B) ((W i.1 ++ B) ++ S i.2)).card ≤ E) :
    let V := fun i : Ξ × Λ => (W i.1 ++ B) ++ S i.2
    let C := (L : ℝ) + 3 * b
    Observation A B h d E L τ (mass t T / A.rank B) (1 + p * C) p C t T
      (a.prod e) V (meanCounts A (A.fullImage B) (a.prod e) V) := by
  intro V C
  have hm : Mixer A (a.prod e) V ((n : ℝ)^(-12:ℝ)) := (f.mixer.suffix B).append e S
  have hbound (v : List ι) (hv : v.length ≤ L) : A.rank B - A.rank v ≤ d := by
    exact (Nat.sub_le_sub_left (Finset.card_le_card (A.act_subset_fullImage _ _)) _).trans
      (f.loss v (hv.trans hL))
  have htest := z.lift hp e S hs hx
  refine ⟨by omega, hcost, hret, hbound h (by omega), hlower,
    meanCounts_nonneg _ _ _ _, sum_meanCounts _ _ _ _,
    output_prob A _ _ hm _ (A.fullImage_nonempty B), hmiss, ?_, htest⟩
  have hstart := htest [] (hbound _ (by simp only [List.length_append, List.length_nil]; omega))
  simp only [List.append_nil, List.length_nil, Nat.cast_zero, add_zero] at hstart
  have hn : 1 ≤ (n : ℝ) := by
    have h := A.card_pos
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  apply (occupancy_error A t T _ _ hm _ (A.fullImage_nonempty B)).trans
  exact (add_le_add hstart (mass_tiny t T hn)).trans_eq (add_comm _ _)

theorem observe (z : AppendLoss A B b d p t T a W) (hp : 0 ≤ p)
    (hτ : 0 < τ) (hk : 4 ≤ K * τ)
    (hsmall : (2 : ℝ)^K * (8 * (d₀ : ℝ)) ≤ A.rank B * τ)
    (hn : n ≤ 2 ^ ℓ) (hℓ : 0 < ℓ) (hL : (ℓ + 1) * b ≤ 2 * H) :
    let L := (ℓ + 1) * b
    let C := (L : ℝ) + 3 * b
    ∃ (h : List ι) (Λ : Type) (_ : Fintype Λ) (e : FiniteLaw Λ) (V : Λ → List ι)
      (μ : Fin n → ℝ), Observation A B h d ((ℓ+1) * d₀) L τ
        (mass t T / A.rank B) (1 + p * C) p C t T e V μ := by
  intro L C
  let G := fun i => W i ++ B
  obtain ⟨is, hl, ht, hfloor⟩ := f.trajectory_law hτ hk hsmall hn hℓ
  let ts := pathTerms [] G is
  let e := suffixLaw ts ht
  let S := ts.get
  let V := fun i : Ξ × Fin ts.length => G i.1 ++ S i.2
  let h := pathWord G is
  have hi : 0 < is.length := hl.symm ▸ hℓ
  have hcost (i : Ξ) : (G i).length ≤ b := by
    rw [show G i = W i ++ B from rfl, List.length_append]
    exact f.cost i
  have hb : B.length ≤ b := by
    obtain ⟨i, _⟩ := a.exists_le_mean fun _ => 0
    exact (Nat.le_add_left _ _).trans (f.cost i)
  have hs (j : Fin ts.length) : (S j).length ≤ ℓ * b :=
    (length_of_mem_pathTerms (a := []) (Nat.zero_le b) hcost is (S j)
      (List.get_mem ts j)).trans_eq (by rw [hl])
  have hlen : L = ℓ * b + b := Nat.succ_mul _ _
  refine ⟨h, Ξ × Fin ts.length, inferInstance, a.prod e, V,
    meanCounts A (A.fullImage B) (a.prod e) V,
    f.observe_suffix z hp e S ?_ hL (full_path A B W is hi)
      (fun j => (hs j).trans (by omega)) ?_ ?_ hfloor ?_⟩
  · have hword : h.length ≤ ℓ * b := (length_pathWord hcost is).trans_eq (by rw [hl])
    omega
  · intro j
    exact (suffix_subset A B W is (S j) (List.get_mem ts j)).2
  · intro i
    rw [List.length_append]
    exact (Nat.add_le_add (hcost _) (hs _)).trans_eq
      ((Nat.add_comm _ _).trans hlen.symm)
  · intro i
    exact (f.suffix_missing is hi (S i.2) (List.get_mem ts i.2) i.1).trans_eq (by rw [hl])

end Cerny.Scale.FullInput
