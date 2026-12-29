module

public import Cerny.RatioTwoSites
public import Cerny.RecordsWeightInput

/-!
# Physical ratio two, (2). Deleting all failing pairs on one list

The term for initial missing cells is charged once. Only the weighted
calibration error is multiplied by the list length.
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Finset Diffuse Pulse Stat Weight

variable {ι : Type*} {n T D : ℕ} {A : DFA ι (Fin n)} {X Y Z : Finset (Fin n)}
    {p : Fin n → ℝ} {c M E : ℝ} {w u : List ι} {L : Finset (List ι)}
    {G : Draw ι} {C : G.Ω → Finset (Fin n)}

def badAt (A : DFA ι (Fin n)) (p : Fin n → ℝ) (c : ℝ)
    (Z : Finset (Fin n)) (w v : List ι) :=
  Z.filter fun z => c/8 ≤ |A.pushRow (v++w) p z - 1|

theorem loss_list {H : Finset (Fin n)} (hh : H ⊆ Z) (hl : Z.card - H.card ≤ 2*D) :
    (Z.card : ℝ) - (passes A p c L w H).card ≤
      2*D + ∑ v ∈ L, ((badAt A p c Z w v).card:ℝ) := by
  classical
  have hs : H \ passes A p c L w H ⊆ L.biUnion (badAt A p c Z w) := by
    intro z hz
    obtain ⟨hz,hb⟩ := mem_sdiff.mp hz
    apply mem_biUnion.mpr
    by_contra hn
    exact hb (mem_filter.mpr ⟨hz, fun v hv =>
      lt_of_not_ge fun he => hn ⟨v,hv,mem_filter.mpr ⟨hh hz,he⟩⟩⟩)
  have hu := (card_le_card hs).trans card_biUnion_le
  rw [card_sdiff_of_subset (show passes A p c L w H ⊆ H from filter_subset _ _)] at hu
  rw [sub_le_iff_le_add]
  exact_mod_cast (show Z.card ≤ 2*D + (∑ v ∈ L, (badAt A p c Z w v).card) +
    (passes A p c L w H).card by omega)

theorem loss_mean (q : Calibration A Y G X Z u p 2 c T M E)
    (hh : ∀ i, C i ⊆ Z) (hl : ∀ i, Z.card - (C i).card ≤ 2*D)
    (ht : ∀ v ∈ L, v.length ≤ T) :
    (Y.card:ℝ) - 2 * G.law.mean
      (fun i => ((trim A p c L (fun i => G.word i ++ u) C i).card:ℝ)) ≤
        M + 4*D + 2*L.card*E := by
  let f := fun v i => ((badAt A p c Z (G.word i ++ u) v).card:ℝ)
  have ht' (v) (hv : v ∈ L) : G.law.mean (f v) ≤ E := by
    simpa only [f,badAt,List.append_assoc] using q.test v (ht v hv)
  let g := fun i => ((trim A p c L (fun i => G.word i ++ u) C i).card:ℝ)
  have ha : G.law.mean (fun i => (Z.card:ℝ) - g i) ≤
      G.law.mean (fun i => 2*(D:ℝ) + ∑ v ∈ L, f v i) :=
    G.law.mean_mono fun i => loss_list (hh i) (hl i)
  rw [G.law.mean_sub, G.law.mean_const, G.law.mean_add, G.law.mean_const,
    G.law.mean_sum L f] at ha
  have hb := sum_le_sum ht'
  rw [sum_const,nsmul_eq_mul] at hb
  have hm : (Y.card:ℝ) - 2*Z.card ≤ M := by
    have hs : (Y.card:ℝ) ≤ ↑(Y.card - 2*Z.card) + 2*(Z.card:ℝ) := by
      exact_mod_cast (show Y.card ≤ (Y.card - 2*Z.card) + 2*Z.card by omega)
    linarith only [hs, q.input.miss]
  change (Y.card:ℝ) - 2 * G.law.mean g ≤ _
  linarith only [ha,hb,hm]

end Cerny.RatioTwo
