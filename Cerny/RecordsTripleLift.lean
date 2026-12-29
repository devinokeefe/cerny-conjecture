module

public import Cerny.RecordsTripleRead
public import Cerny.PhaseDiffuseInitial

/-! # Ratio three. Terminal fibres with exact readings through the selector. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

variable {τ p₀ b₀ : ℝ} {D₀ : ℕ}

theorem actual {z : Fin n} {v : List ι}
    (h : UniqueOrigin (A.fullImage w) (fun y => A.evalFrom y D) z) :
    cell A Y (v++w) z = cell A Y (v++w++D) (A.evalFrom z D) := by
  ext x
  simp only [cell,Finset.mem_filter]
  conv_rhs => rw [DFA.evalFrom_of_append]
  have hx : A.evalFrom x (v++w) ∈ A.fullImage w :=
    A.fullImage_append_subset v w (A.mem_fullImage.mpr ⟨x,rfl⟩)
  exact and_congr_right (fun _ => ⟨fun he => by rw [he], h _ hx⟩)

theorem disjoint (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (v : List ι)
    (Z : Finset (Fin n)) :
    (triples A Y v Z : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro S hS T hT hne
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hS
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hT
  apply Finset.disjoint_left.mpr
  intro z hz hz'
  exact hne (congrArg _ ((Finset.mem_filter.mp hz).2.symm.trans (Finset.mem_filter.mp hz').2))

theorem keep_selector (a : Input A Y w Z 3 M) (hZ : Z ⊆ A.fullImage w)
    (hprice : (A.rank w:ℝ) - (A.act (A.fullImage w) D).card ≤ b₀) :
    ∃ V ⊆ Z, Input A Y w V 3 (M + 6*b₀) ∧
      ∀ z ∈ V, UniqueOrigin (A.fullImage w) (fun y => A.evalFrom y D) z := by
  obtain ⟨I,hi,hu⟩ := remove_bad_origins (A.fullImage w) ∅ (fun y => A.evalFrom y D)
  rw [Finset.card_empty, add_zero] at hi
  have hI : (I.card:ℝ) ≤ 2*b₀ := by
    apply (Nat.cast_le.mpr hi).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub Finset.card_image_le]
    exact mul_le_mul_of_nonneg_left hprice (by norm_num)
  refine ⟨Z\I,Finset.sdiff_subset,⟨fun z hz => a.size z (Finset.mem_sdiff.mp hz).1,?_⟩,?_⟩
  · have h : Y.card - 3*(Z\I).card ≤ (Y.card-3*Z.card)+3*I.card := by
      have : Z.card-I.card ≤ (Z\I).card := Finset.le_card_sdiff _ _
      omega
    apply (Nat.cast_le.mpr h).trans
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add a.miss (by linarith only [hI])
  · intro z hz
    obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp hz
    exact (hu z (hZ h₁) h₂).1

theorem retain (a : Input A Y w Z 3 M) (hZ : Z ⊆ A.fullImage w)
    (hprice : (A.rank w:ℝ) - (A.act (A.fullImage w) D).card ≤ b₀)
    (g : Route A Y G B D₀ τ) (ht : thinOn A Y G 3 e) (he : 0 ≤ e)
    (hρ : Reads A w ρ (L+B) E) (hρ' : Reads A w ρ' (L+B) E)
    (hz : ∀ y ∉ Y, ρ y = 0) (hz' : ∀ y ∉ Y, ρ' y = 0) :
    ∃ C, Terminal A Y D ρ ρ' G.law C L (M+6*b₀+6*D₀) E e := by
  obtain ⟨V,hV,hinput,huniq⟩ := keep_selector a hZ hprice
  obtain ⟨C,hC,hsize,hloss,hpair,_⟩ := initial_cells hinput g ht he
  refine ⟨fun i => triples A Y (G.word i ++ w) (C i), ?_, ?_, fun _ => disjoint .., ?_, ?_,
    ?_, ?_, ?_⟩
  · intro i T hT
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
    exact Finset.filter_subset _ _
  · intro i T hT
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
    exact hsize i z hz
  · intro i T hT
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
    exact ⟨_,_,actual (huniq z (hC i hz))⟩
  · intro i
    simp only [triples,Finset.card_image_of_injOn (distinct (hsize i))]
    have h : Y.card - 3*(C i).card ≤ (Y.card-3*V.card)+6*D₀ := by
      have := hloss i
      omega
    apply (Nat.cast_le.mpr h).trans
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    exact add_le_add hinput.miss le_rfl
  · intro x hx y hy hne
    apply le_trans _ (hpair x y)
    apply G.law.mean_mono
    intro i
    apply flag_mono
    rintro ⟨T,hT,hx',hy'⟩
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hT
    have h₁ := (Finset.mem_filter.mp hx').2
    have h₂ := (Finset.mem_filter.mp hy').2
    exact ⟨hx,hy,hne,h₁.trans h₂.symm,h₁.symm ▸ hz⟩
  · intro i
    exact hρ.triples_test hz (g.room i) (hsize i) ((hC i).trans (hV.trans hZ))
  · intro i
    exact hρ'.triples_test hz' (g.room i) (hsize i) ((hC i).trans (hV.trans hZ))

end Cerny.Triple

