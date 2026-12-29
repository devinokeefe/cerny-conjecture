module

public import Cerny.ThreeMarkerMenu
public import Cerny.ThreeMarkerRequest

/-!
# First tree (4)–(6). A bounded menu of children at each node
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Tree

open Stat Diffuse Finset
open scoped Classical

variable {n K B J : ℕ} {ι : Type*} {A : DFA ι (Fin n)} {Y S Z T B₀ C : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d : ℝ} {h u v w : List ι}
    {I : Finset (Finset (Fin n))}

def regular (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n))
    (w : List ι) (C : Finset (Fin n)) := Disjoint (A.hits Y w C) B₀

def pending (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n)) (ρ : Fin n → ℝ)
    (G : Draw ι) (w : List ι) (C : Finset (Fin n)) (i : G.Ω) : Prop :=
  fits ρ (A.hits Y w C) ∧ ¬ regular A Y B₀ w C ∧ ¬ regular A Y B₀ (G.word i ++ w) C

def fail (A : DFA ι (Fin n)) (Y B₀ : Finset (Fin n))
    (G : Draw ι) (w : List ι) (C : Finset (Fin n)) (i : G.Ω) : Prop :=
  ¬ regular A Y B₀ (G.word i ++ w) C ∨
    ∃ y ∈ A.hits Y w C, (cell A Y (G.word i) y).card ≠ 1

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
include a

theorem irregular_probability (hf : fits ρ (A.hits Y w C)) :
    G.law.prob (fun i => ¬ regular A Y B₀ (G.word i ++ w) C) ≤ e := by
  refine le_trans ?_ (a.avoid _ (show A.hits Y w C ⊆ Y from filter_subset _ _) hf.le_two)
  apply G.law.prob_mono
  intro i hi
  obtain ⟨x,hx,hb⟩ := not_disjoint_iff.mp hi
  exact ⟨x,hb,A.mem_hits.mpr ⟨a.returns i (A.mem_act.mpr ⟨x,(A.mem_hits.mp hx).1,rfl⟩),
    by simpa only [DFA.evalFrom_of_append] using (A.mem_hits.mp hx).2⟩⟩

theorem pending_probability (he : 0 ≤ e) (w : List ι) (C : Finset (Fin n)) :
    G.law.prob (pending A Y B₀ ρ G w C) ≤ e := by
  by_cases hf : fits ρ (A.hits Y w C)
  · exact le_trans (G.law.prob_mono fun _ h => h.2.2) (irregular_probability a hf)
  exact le_trans (G.law.mean_le fun i =>
    (flag_of_false (show ¬ pending A Y B₀ ρ G w C i from fun h => hf h.1)).le) he

theorem fail_probability (hf : fits ρ (A.hits Y w C)) (hr : regular A Y B₀ w C) :
    G.law.prob (fail A Y B₀ G w C) ≤ 4*e := by
  apply le_trans (G.law.prob_or_le _ _)
  have ht : (A.hits Y w C).card = 3 := three a (filter_subset _ _) hf hr
  have hh : G.law.prob (fun i => ∃ y ∈ A.hits Y w C,
      (cell A Y (G.word i) y).card ≠ 1) ≤ 3*e := by
    apply le_trans (G.law.prob_exists_le_sum (A.hits Y w C)
      (fun y i => (cell A Y (G.word i) y).card ≠ 1))
    apply le_trans (b := ∑ _y ∈ A.hits Y w C, e)
    · exact sum_le_sum fun y hy =>
        a.single y (A.mem_hits.mp hy).1 (fun h => disjoint_left.mp hr hy h)
    rw [sum_const,nsmul_eq_mul,ht,Nat.cast_ofNat]
  exact (add_le_add (irregular_probability a hf) hh).trans_eq (by ring)

theorem children (he : 0 ≤ e) (hj : 0 < J)
    (hs : (5*e)^J * (candidates n K).card < 1)
    (I : Finset (Finset (Fin n))) (w : List ι) :
    ∃ F : Finset G.Ω, F.card ≤ J ∧ F.Nonempty ∧
      (∀ i ∈ F, ((Menu.left I (pending A Y B₀ ρ G w) i).card:ℝ) ≤ 5*e*I.card) ∧
      ∀ C ∈ candidates n K, fits ρ (A.hits Y w C) → regular A Y B₀ w C →
        ∃ i ∈ F, regular A Y B₀ (G.word i++w) C ∧
          ∀ y ∈ A.hits Y w C, (cell A Y (G.word i) y).card = 1 := by
  let U := (candidates n K).filter fun C => fits ρ (A.hits Y w C) ∧ regular A Y B₀ w C
  have h₁ : ∀ C ∈ I, G.law.prob (pending A Y B₀ ρ G w C) ≤ e :=
    fun C _ => pending_probability a he w C
  have h₂ : ∀ C ∈ U, G.law.prob (fail A Y B₀ G w C) ≤ 4*e :=
    fun _ h => fail_probability a (mem_filter.mp h).2.1 (mem_filter.mp h).2.2
  obtain ⟨F,hF,hN,hg,h₃⟩ := Menu.choose he h₁ h₂ J
  have h₄ := h₃.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card (show U ⊆ candidates n K from filter_subset _ _)))
    (by positivity)) hs)
  refine ⟨F,hF,hN hj,hg,?_⟩
  intro C hc hf hr
  by_contra hn
  have hm : C ∈ U.filter (fun C => ∀ i ∈ F, fail A Y B₀ G w C i) := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hc,hf,hr⟩,?_⟩
    intro i hi
    unfold fail
    by_contra! h'
    exact hn ⟨i,hi,h'⟩
  have hl : 0 < (U.filter fun C => ∀ i ∈ F, fail A Y B₀ G w C i).card :=
    card_pos.mpr ⟨C,hm⟩
  exact h₄.not_ge (by exact_mod_cast (show 1 ≤ _ from hl))

end Cerny.Triple.Tree
