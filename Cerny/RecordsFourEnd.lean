module

public import Cerny.RecordsFourInput
public import Cerny.RecordsTripleLift

/-!
# Preserving tests under the common selector

Only labels with unique antecedents are retained. The loss in the
terminal mass is controlled by the length of the selector and by
the total deviation, both measured against the last price.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

structure Ends (A : DFA ι (Fin n)) (p : Fin n → ℝ) (u D : List ι)
    (T R : Finset (Fin n)) (M : ℕ) : Prop where
  in_image : T ⊆ A.fullImage u
  small : ∀ z ∈ T, (A.wordFibre u z).card ≤ M
  single : ∀ z ∈ T, UniqueOrigin (A.fullImage u) (fun y => A.evalFrom y D) z
  deviation : ∀ z ∈ T, |A.pushRow u p z - 1| ≤ radius 4
  mass : 97/100 * R.card ≤ ∑ z ∈ T, A.pushRow u p z

theorem keep (hp : ∑ x, p x = (R.card:ℝ))
    (hr : ∀ v : List ι, (R.card:ℝ) - A.rank v ≤ p₀*v.length)
    (hl : p₀*u.length ≤ e)
    (hd : (∑ z ∈ A.fullImage u, |A.pushRow u p z - 1|) ≤ e)
    (hM : 0 < M) (he : 38*e + n/(M:ℝ) + 2*(p₀*D.length) ≤ 3/100*R.card) :
    ∃ T, Ends A p u D T R M := by
  let L := live A (retained A p u (radius 4)) u M
  have hdev (W : Finset (Fin n)) (hW : W ⊆ A.fullImage u) :
      |∑ z ∈ W, A.pushRow u p z - (W.card:ℝ)| ≤ e := by
    have ht := (abs_sum_le_sum_abs (fun z => A.pushRow u p z - 1) W).trans
      ((sum_le_sum_of_subset_of_nonneg hW (fun _ _ _ => abs_nonneg _)).trans hd)
    rwa [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at ht
  have hr' := hdev _ (Subset.refl (A.fullImage u))
  rw [sum_push_image,hp] at hr'
  have hr'' : |(R.card:ℝ) - A.rank u| ≤ e := hr'
  have hlive := coverage A p (radius_pos (by decide : 1 ≤ 4)) hM
    (Subset.refl (A.fullImage u))
  have hc : (A.rank u : ℝ) ≤ L.card + 32 * e + n/(M:ℝ) := by
    refine le_trans hlive (add_le_add (add_le_add le_rfl ?_) le_rfl)
    unfold radius
    norm_num
    linarith only [hd]
  obtain ⟨I,hi,huniq⟩ :=
    remove_bad_origins (A.fullImage u) ∅ (fun y => A.evalFrom y D)
  rw [card_empty, add_zero] at hi
  have hI : (I.card : ℝ) ≤ 4*e + 2*(p₀*D.length) := by
    apply (Nat.cast_le.mpr hi).trans
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub card_image_le]
    change 2*((A.rank u:ℝ) - (A.act (A.fullImage u) D).card) ≤ _
    rw [← DFA.fullImage_append]
    change 2*((A.rank u:ℝ) - A.rank (u++D)) ≤ _
    have hu := hr (u ++ D)
    rw [List.length_append, Nat.cast_add] at hu
    linarith only [hu, (abs_le.mp hr'').1, hl]
  have hT : L \ I ⊆ A.fullImage u :=
    fun _ hz => (mem_filter.mp (mem_sdiff.mp hz).1).2.1
  refine ⟨L \ I, hT, fun _ hz => (mem_filter.mp (mem_sdiff.mp hz).1).2.2,
    fun z hz => (huniq z (hT hz) (mem_sdiff.mp hz).2).1,
    fun _ hz => (mem_filter.mp (mem_filter.mp (mem_sdiff.mp hz).1).1).2, ?_⟩
  have hL : (L.card:ℝ) ≤ (L\I).card + (I.card:ℝ) := by
    exact_mod_cast (show L.card ≤ (L\I).card + I.card by
      have : L.card - I.card ≤ (L\I).card := le_card_sdiff _ _
      omega)
  linarith only [he, hc, hI, hL, (abs_le.mp (hdev _ hT)).1, (abs_le.mp hr'').2]

theorem Ends.small_image (h : Ends A p u D T R M) :
    ∀ z ∈ A.act T D, (A.wordFibre (u ++ D) z).card ≤ M := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hz
  have he : A.wordFibre (u ++ D) (A.evalFrom x D) = A.wordFibre u x := by
    ext i
    simp only [DFA.wordFibre,mem_filter,mem_univ,true_and,DFA.evalFrom_of_append]
    exact ⟨h.single x hx _ (A.mem_fullImage.mpr ⟨i,rfl⟩), fun h' => by rw [h']⟩
  rw [he]
  exact h.small x hx

theorem Ends.capped (h : Ends A p u D T R M) {v : List ι} (hc : Capped A X (v ++ u) T) :
    Capped A X (v ++ (u ++ D)) (A.act T D) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hz
  rw [← List.append_assoc, ← Triple.actual (h.single x hx)]
  exact hc x hx

end Cerny.Four

