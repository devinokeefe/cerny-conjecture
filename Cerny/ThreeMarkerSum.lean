module

public import Cerny.ThreeMarkerActive
public import Cerny.RecordsTripleCount

/-!
# Selector pulses (8). Summed active and agreement bounds

The choice of a double witness at each label precedes both terminal and
incoming draws. Consequently the two incidence estimates sum over Y
with no price for guessing one member of the tested list.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Incidence

open Finset Stat _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B H : ℕ} {ι : Type*} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {Y Z B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d M E : ℝ} {D h : List ι}
    {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}

theorem sum_flags (a : Data A Y G ρ ρ' Z B₀ h B K e d)
    (t : Terminal A Y D ρ ρ' p C H M E e)
    (hn : 0 < n) (he : 0 ≤ e) (hd : 0 ≤ d)
    (f : Fin n → List ι) (hf : ∀ x, A.act Y (f x) ⊆ Y)
    (m : Code ι) (L : Finset (List ι)) (R : ℕ) :
    p.mean (fun i => G.law.mean (fun j => ∑ x ∈ Y,
      (flag (Active A Y B₀ ρ (f x) (G.word j) (C i) x) +
      flag (Agree A Y m L (C i) x)))) ≤
    n * (3*e + 2*R*e) + d*(Kernel.wide A Y D R).card + (m.large A Y L R).card := by
  let s := fun x i j => flag (Active A Y B₀ ρ (f x) (G.word j) (C i) x) +
    flag (Agree A Y m L (C i) x)
  let F := 3*e + 2*R*e + (Kernel.wide A Y D R).card * (d/n)
  let V := m.large A Y L R
  have h (x) (hx : x ∈ Y) :
      p.mean (fun i => G.law.mean (s x i)) ≤ F + flag (x ∈ V) := by
    simp only [s,FiniteLaw.mean_add,FiniteLaw.mean_const]
    have ha := active_bound a t he hd (hf x) hx R
    have hg := agree_bound t he hx m L R
    unfold FiniteLaw.prob at ha hg
    dsimp only [F,V]
    linarith only [ha,hg]
  have hc (i) :
      G.law.mean (fun j => ∑ x ∈ Y, s x i j) =
      ∑ x ∈ Y, G.law.mean (s x i) :=
    G.law.mean_sum Y (fun x j => s x i j)
  change p.mean (fun i => G.law.mean (fun j => ∑ x ∈ Y, s x i j)) ≤ _
  simp_rw [hc]
  rw [p.mean_sum Y (fun x i => G.law.mean (s x i))]
  apply le_trans (sum_le_sum h)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Sparse.flag_sum,filter_mem_eq_inter,
    inter_eq_right.mpr (show V ⊆ Y from filter_subset _ _)]
  have hy : (Y.card : ℝ) ≤ n := by exact_mod_cast (card_le_univ Y).trans_eq (Fintype.card_fin n)
  apply add_le_add _ le_rfl
  apply le_trans (mul_le_mul_of_nonneg_right hy (show 0 ≤ F by unfold F; positivity))
  apply le_of_eq
  have hn' : 0 < (n : ℝ) := by positivity
  unfold F
  field_simp

end Cerny.Triple.Incidence
