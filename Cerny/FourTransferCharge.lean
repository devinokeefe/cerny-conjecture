module

public import Cerny.FourTransferMenu
public import Cerny.FourTransferHits
public import Cerny.RecordsStopSparse

/-! # Coupling (70). Charge heavy targets and coalesced alternatives -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan
open scoped Classical

universe u

variable {n B d t h T C k L r : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {a b v w : List ι} {α ρ D E F : ℝ} {G : Draw ι}
    {Y U X Z : Finset (Fin n)}

variable {x y : Fin n → Fin n}

theorem menu_charge (g : Route A (A.fullImage a) G B d ρ)
    (hu : α*n ≤ A.rank b) (hl : B+t+a.length+T ≤ h)
    (hloss : ∀ w : List ι, w.length ≤ h →
      (↑(A.rank b - (A.act (A.fullImage b) (w++b)).card):ℝ) ≤ D)
    (hv : v.length ≤ T)
    (hs : X ⊆ A.fullImage a)
    (hf : ∃ u : List ι, u.length ≤ t ∧ ∀ i ∈ X, A.evalFrom i (u++a) = x i)
    (hz : ∀ i ∈ X, A.evalFrom (x i) (v++b) ∈ Z) :
    α*X.card ≤ transferFee n d ρ D + Z.card := by
  obtain ⟨u,hu',he⟩ := hf
  refine coverage g hs (U:=A.fullImage b) hu ?_
  intro j
  have hlen : (G.word j ++ ((u++a)++v)).length ≤ h := by
    have := g.room j
    simp only [List.length_append]
    omega
  have hh := hloss _ hlen
  rw [List.append_assoc,List.append_assoc (u++a)] at hh
  apply hit_charge hh
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz'
  obtain ⟨i,hi,rfl⟩ := A.mem_act.mp hz'
  rw [DFA.evalFrom_of_append, he i hi]
  exact hz i hi

theorem sum_flag_eq {σ : Type*} (I : Finset σ) (f : σ → Prop) [DecidablePred f] :
    ∑ i ∈ I, flag (f i) = ((I.filter f).card:ℝ) := by
  have h : ∑ i ∈ I, flag (f i) = ∑ _i ∈ I.filter f, (1:ℝ) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro i _
    by_cases h : f i <;> simp [h]
  rw [h,sum_const,nsmul_eq_mul,mul_one]

theorem Menu.targets (h : Menu A a t X x y) (i) (hi : i ∈ X) :
    x i ∈ A.fullImage a ∧ y i ∈ A.fullImage a := by
  obtain ⟨f,_,hf⟩ := h.left
  obtain ⟨g,_,hg⟩ := h.right
  rw [← hf i hi,← hg i hi,DFA.evalFrom_of_append,DFA.evalFrom_of_append]
  exact ⟨A.mem_act.mpr ⟨_,mem_univ _,rfl⟩, A.mem_act.mpr ⟨_,mem_univ _,rfl⟩⟩

variable (g : Route A (A.fullImage a) G B d ρ)
    (hu : α*n ≤ A.rank b) (hl : B+t+a.length+T ≤ h)
    (hloss : ∀ w : List ι, w.length ≤ h →
      (↑(A.rank b - (A.act (A.fullImage b) (w++b)).card):ℝ) ≤ D)
    (m : Menu A a t X x y)

include g hu hl hloss m in
theorem menu_heavy (hc : 0 < C) (v : List ι) (hv : v.length ≤ T) :
    α * ∑ i ∈ X, Short.heavy A b C (x i) v ≤ transferFee n d ρ D + n/(C:ℝ) := by
  unfold Short.heavy
  rw [sum_flag_eq]
  refine le_trans (menu_charge (v:=v) (x:=x) g hu hl hloss hv
    ((filter_subset _ _).trans m.sub) ?_ ?_) (add_le_add le_rfl (largeTargets_bound A b hc))
  · obtain ⟨u,hu,he⟩ := m.left
    exact ⟨u,hu,fun i hi => he i (mem_filter.mp hi).1⟩
  exact fun _ h => (mem_filter.mp h).2

include g hu hl hloss m in
theorem menu_apart
    (hfast : ∀ v : List ι, v.length ≤ T →
      (↑(A.rank a - (A.act (A.fullImage a) v).card):ℝ) ≤ F)
    (v : List ι) (hv : v.length ≤ T) :
    α*X.card-transferFee n d ρ D-2*F ≤ α * ∑ i ∈ X, Short.apart A (x i) (y i) v := by
  let W := X.filter fun i => A.evalFrom (x i) v ≠ A.evalFrom (y i) v
  obtain ⟨I,hI,he⟩ := remove_bad_origins (A.fullImage a) ∅ (fun z => A.evalFrom z v)
  rw [card_empty,add_zero] at hI
  have hc : ((A.act I (v++b)).card:ℝ) ≤ 2*F := by
    refine le_trans (Nat.cast_le.mpr ((A.card_act_le I _).trans hI)) ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (hfast v hv) (by norm_num)
  have hh : α*(X \ W).card ≤ transferFee n d ρ D + 2*F := by
    refine le_trans (menu_charge (v:=v) (x:=x) g hu hl hloss hv
      (sdiff_subset.trans m.sub) ?_ ?_) (add_le_add le_rfl hc)
    · obtain ⟨u,hu,hf⟩ := m.left
      exact ⟨u,hu,fun i hi => hf i (mem_sdiff.mp hi).1⟩
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    obtain ⟨hx,hy⟩ := m.targets i hi
    apply A.mem_act.mpr
    refine ⟨x i,?_,rfl⟩
    by_contra ht
    exact hn (mem_filter.mpr ⟨hi,fun hz =>
      m.diff i hi ((he _ hx ht).1 _ hy hz.symm).symm⟩)
  have hw : W ⊆ X := filter_subset _ _
  rw [card_sdiff_of_subset hw,Nat.cast_sub (card_le_card hw)] at hh
  unfold Short.apart
  rw [sum_flag_eq]
  change _ ≤ α * W.card
  linarith only [hh]

end Cerny.Four
