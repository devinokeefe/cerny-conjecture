module

public import Cerny.ModelDensity

/-!
# Common linear model (56). A joint support estimate

On shared singleton origins all pullbacks contain the original masked
subspace. Restriction costs at most the dimension on the omitted labels
for each new array.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n J : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y S : Finset (Fin n)} {g : Fin J → List ι}
    {W U : Submodule ℚ (Fin n → ℚ)} {c e : ℝ}

def pull (S : Finset (Fin n)) (g : Fin n → Fin n) :
    (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℚ) where
  toFun b x := if x ∈ S then b (g x) else 0
  map_add' b b' := by funext x; by_cases hx : x ∈ S <;> simp [hx]
  map_smul' c b := by funext x; by_cases hx : x ∈ S <;> simp [hx]

@[simp] theorem pull_apply (S : Finset (Fin n)) (g : Fin n → Fin n) (b : Fin n → ℚ) (x : Fin n) :
    pull S g b x = if x ∈ S then b (g x) else 0 := rfl

theorem masked_le_pull (hb : carrier W ⊆ Y)
    {v : List ι} (hg : ∀ b ∈ W, push ℚ A v b ∈ W)
    (hu : ∀ x ∈ S, UniqueOrigin Y (fun y => A.evalFrom y v) x) :
    W.map (mask S) ≤ W.map (pull S (fun y => A.evalFrom y v)) := by
  rintro _ ⟨b,hb',rfl⟩
  refine ⟨_,hg b hb',?_⟩
  funext x
  by_cases hx : x ∈ S
  · simp [hx,push_unique (carrier_sub.mp hb _ hb') (hu x hx)]
  simp [hx]

theorem joint_rank {V : Fin J → Submodule ℚ (Fin n → ℚ)}
    (hV : ∀ j, U ≤ V j) (hm : ∀ j, finrank ℚ (V j) ≤ finrank ℚ W)
    (hcost : (finrank ℚ W:ℝ) ≤ finrank ℚ U + e)
    (s : Finset (Fin J)) :
    (finrank ℚ ↥(U ⊔ s.sup V):ℝ) ≤ finrank ℚ U + s.card * e := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty,sup_bot_eq]; simp
  | @insert j s hj ih =>
    let T := U ⊔ s.sup V
    have hl : U ≤ V j ⊓ T := le_inf (hV _) le_sup_left
    have hle : finrank ℚ (V j ⊔ T : Submodule ℚ (Fin n → ℚ)) + finrank ℚ U ≤
        finrank ℚ W + finrank ℚ T := by
      apply le_trans (Nat.add_le_add_left (Submodule.finrank_mono hl) _)
      rw [Submodule.finrank_sup_add_finrank_inf_eq]
      exact Nat.add_le_add_right (hm _) _
    have hh := (Nat.cast_le (α:=ℝ)).mpr hle
    rw [Nat.cast_add,Nat.cast_add] at hh
    rw [Finset.sup_insert,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,
      sup_left_comm U (V j)]
    change (finrank ℚ ↥(V j ⊔ T):ℝ) ≤ _
    change (finrank ℚ T:ℝ) ≤ _ at ih
    linarith only [hh,ih,hcost]

theorem joint (hb : carrier W ⊆ Y) (hc : 0 < c) (hw : Dense W c e)
    (hg : ∀ j, ∀ b ∈ W, push ℚ A (g j) b ∈ W)
    (hu : ∀ j, ∀ x ∈ S, UniqueOrigin Y (fun y => A.evalFrom y (g j)) x)
    {a : ℝ} (ha : ((Y \ S).card:ℝ) ≤ a) :
    ∃ U : Submodule ℚ (Fin n → ℚ), carrier U ⊆ S ∧
      Dense U c (((J:ℝ)+1)*(a+e)) ∧
      ∀ j, ∀ b ∈ W, pull S (fun y => A.evalFrom y (g j)) b ∈ U := by
  let V j := W.map (pull S (fun x => A.evalFrom x (g j)))
  let T := W.map (mask S)
  let U := T ⊔ univ.sup V
  have hv (j) : T ≤ V j := masked_le_pull hb (hg j) (hu j)
  have hm (j) : finrank ℚ (V j) ≤ finrank ℚ W :=
    (Nat.le_add_right _ _).trans_eq (rank_map_kernel W _)
  have hcost : (finrank ℚ W:ℝ) ≤ finrank ℚ T + c*(a+e) := by
    dsimp only [T]
    rw [finrank_mask]
    exact (hw.omitRank hb S).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ha le_rfl) hc.le))
  have hU : (finrank ℚ U:ℝ) ≤ finrank ℚ W + c*(J*(a+e)) := by
    have h := joint_rank hv hm hcost univ
    rw [card_univ,Fintype.card_fin] at h
    have ht : finrank ℚ T ≤ finrank ℚ W := by
      dsimp only [T]
      rw [finrank_mask]
      exact projRank_le ..
    exact h.trans (add_le_add (Nat.cast_le.mpr ht) (by exact le_of_eq (by ring)))
  refine ⟨U,?_,?_,?_⟩
  · have ht : T ≤ spaceOn ⊤ S := fun _ h => mem_spaceOn.mpr
      ⟨Submodule.mem_top,(supp_carrier h).trans (carrier_mask W S)⟩
    have hle : U ≤ spaceOn ⊤ S := by
      refine sup_le ht (Finset.sup_le fun j _ => ?_)
      rintro _ ⟨b,_,rfl⟩
      exact mem_spaceOn.mpr ⟨Submodule.mem_top,supp_sub.mpr fun x hx => by simp [hx]⟩
    exact carrier_sub.mpr fun b hb' => (mem_spaceOn.mp (hle hb')).2
  · rw [show ((J:ℝ)+1)*(a+e) = e+a+J*(a+e) by ring]
    exact hw.enlarge hb hc.le (show T ≤ U from le_sup_left) ha hU
  intro j b h
  have hv' : V j ≤ U := (Finset.le_sup (f:=V) (mem_univ j)).trans le_sup_right
  exact hv' ⟨b,h,rfl⟩

end Cerny.Model
