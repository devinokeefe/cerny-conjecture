module

public import Cerny.RecordsTripleBill

/-! # Ratio three. Count active and constant triples by a common double witness. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Finset _root_.Cerny.Triple.Tree
open scoped Classical

universe u

variable {n J K B H T : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y Z U : Finset (Fin n)} {G : Draw ι} {e d M E : ℝ}
    {h D g : List ι} {ρ ρ' : Fin n → ℝ}
    {Ω : Type} [Fintype Ω] {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}
    {m : Code ι} {L : Finset (List ι)}


private theorem fixed (c : Certified A Y U ρ ρ' B J m)
    (hL : ∀ v ∈ L, A.act Y v ⊆ Y ∧ v.length ≤ T) :
    ∃ f : Fin n → List ι, (∀ x, A.act Y (f x) ⊆ Y) ∧
      ∀ x, (∃ v ∈ L, ∃ w ∈ m.words, doubleAt A Y U (w++v) x) →
        ∃ v ∈ L, ∃ w ∈ m.words, f x = w++v ∧ doubleAt A Y U (f x) x := by
  have h (x : Fin n) : ∃ u, A.act Y u ⊆ Y ∧
      ((∃ v ∈ L, ∃ w ∈ m.words, doubleAt A Y U (w++v) x) →
        ∃ v ∈ L, ∃ w ∈ m.words, u = w++v ∧ doubleAt A Y U u x) := by
    by_cases hh : ∃ v ∈ L, ∃ w ∈ m.words, doubleAt A Y U (w++v) x
    · obtain ⟨v,hv,w,hw,hx⟩ := hh
      refine ⟨w++v,?_,fun _ => ⟨v,hv,w,hw,rfl,hx⟩⟩
      rw [A.act_append]
      exact (A.act_mono (c.inside w hw) v).trans (hL v hv).1
    exact ⟨[],by simp,fun he => (hh he).elim⟩
  choose f hf H using h
  exact ⟨f,hf,H⟩

theorem count (a : Data A Y G ρ ρ' Z U h B K e d)
    (t : Terminal A Y D ρ ρ' p C H M E e) (c : Certified A Y U ρ ρ' B J m)
    (hroom : (J+J+2)*B + T ≤ H) (hL : ∀ v ∈ L, A.act Y v ⊆ Y ∧ v.length ≤ T) :
    ∃ f : Fin n → List ι, (∀ x, A.act Y (f x) ⊆ Y) ∧
      ∀ i j, ((C i).card:ℝ) ≤ 100*(1+2*(m.words.card:ℝ))*L.card*E +
        ∑ x ∈ Y, (flag (Active A Y U ρ (f x) (G.word j) (C i) x) +
          flag (Agree A Y m L (C i) x)) := by
  obtain ⟨f,hf,Hf⟩ := fixed c hL
  refine ⟨f,hf,?_⟩
  intro i j
  let b := bill A Y ρ ρ' m L (G.word j)
  let s := fun x => flag (Active A Y U ρ (f x) (G.word j) (C i) x) +
    flag (Agree A Y m L (C i) x)
  have hn (x) : 0 ≤ s x := add_nonneg (flag_nonneg _) (flag_nonneg _)
  have hp (V) (hV : V ∈ C i) : 1 ≤ 100*b V + ∑ x ∈ V, s x := by
    by_cases hgood : b V < 1/100
    swap
    · exact le_add_of_le_of_nonneg (by linarith only [hgood]) (sum_nonneg fun _ _ => hn _)
    refine le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (bill_nonneg _)) ?_
    by_cases hd : ∃ x ∈ V, ∃ v ∈ L, ∃ w ∈ m.words, doubleAt A Y U (w++v) x
    · obtain ⟨x,hx,h⟩ := hd
      obtain ⟨v,hv,w,hw,he,hx'⟩ := Hf x h
      have htest := (bill_pass hgood v hv).2 w hw
      have ha : Active A Y U ρ (f x) (G.word j) (C i) x :=
        ⟨hx',V,hV,hx,he.symm ▸ htest.1,he.symm ▸ htest.2⟩
      apply le_trans _ (single_le_sum (f:=s) (fun x _ => hn x) hx)
      exact le_add_of_le_of_nonneg (flag_of_true ha).ge (flag_nonneg _)
    obtain ⟨x,hx⟩ := card_pos.mp ((by decide : 0 < 3).trans_eq (t.card i V hV).symm)
    have ha : Agree A Y m L (C i) x := by
      refine ⟨V,hV,hx,?_⟩
      intro v hv
      obtain ⟨h₁,h₂⟩ := bill_pass hgood v hv
      exact c.uniform v V (t.card i V hV) h₁ (fun w hw => (h₂ w hw).1)
        (fun w hw y hy h => hd ⟨y,hy,v,hv,w,hw,h⟩)
    apply le_trans _ (single_le_sum (f:=s) (fun x _ => hn x) hx)
    exact le_add_of_nonneg_of_le (flag_nonneg _) (flag_of_true ha).ge
  have hsub : (C i).biUnion id ⊆ Y := by
    intro x hx
    obtain ⟨V,hV,hx⟩ := mem_biUnion.mp hx
    exact t.mem i V hV hx
  have hj := sum_le_sum_of_subset_of_nonneg hsub (f:=s) (fun _ _ _ => hn _)
  rw [sum_biUnion (t.disjoint i)] at hj
  have hcost := bill_bound a t c hroom hL i j
  have hsum := sum_le_sum hp
  rw [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib, ← mul_sum] at hsum
  exact hsum.trans (add_le_add
    ((mul_le_mul_of_nonneg_left hcost (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by ring)) hj)

end Cerny.Triple

