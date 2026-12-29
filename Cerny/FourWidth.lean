module

public import Cerny.FourCanonical
public import Cerny.FourDeath

/-!
# Selector pulses (29)–(30). Support of a whole survival class

Every member of a nonempty class shares one short death with a
chosen representative. Appending the eraser kills all such members
at once, so only the nonsingleton origins are needed.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Diffuse
open scoped Classical

variable {n B H d t s T : ℕ} {ι : Type*}
    {A : DFA ι (Fin n)} {a J D v w : List ι} {Y : Finset (Fin n)}
    {U W : Submodule ℚ (Fin n → ℚ)} {x y : Fin n}

def nameRows (A : DFA ι (Fin n)) (a : List ι) (W U : Submodule ℚ (Fin n → ℚ))
    (s T : ℕ) (i : Names n) : Set (Fin n → ℚ) :=
  {b | Primitive W U s b ∧ name A a U T b = i}

theorem classSpan_image (A : DFA ι (Fin n)) (a : List ι)
    (W U : Submodule ℚ (Fin n → ℚ)) (s : ℕ) (w : List ι) (T : ℕ)
    (i : Names n) :
    (classSpan A a W U s w T {i}).map (push ℚ A w) ≤
      Submodule.span ℚ (nameRows A a W U s T i) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro b ⟨j,hj,hb,he⟩
  rw [mem_singleton] at hj
  subst j
  exact Submodule.subset_span (s:= nameRows A a W U s T i) ⟨hb.2,he⟩

theorem erase_name (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (ha : Y ⊆ A.fullImage a) (hc : A.StronglyConnected)
    (hl : w.length ≤ 2*H) (hm : 3 ≤ (cell A Y w y).card)
    (hr : n + a.length + w.length + a.length ≤ T) (i : Names n) :
    ∃ v, (v++a).length ≤ T ∧
      ∀ b ∈ nameRows A a W U s T i, push ℚ A (v++a++J) b = 0 := by
  by_cases he : (nameRows A a W U s T i).Nonempty
  swap
  · exact ⟨[],by simp only [List.nil_append]; omega,fun b hb => (he ⟨b,hb⟩).elim⟩
  obtain ⟨b,hb,he⟩ := he
  have hx : ∃ x, b x ≠ 0 := by
    by_contra! h
    exact hb.live (by rw [show b = 0 from funext h]; exact U.zero_mem)
  obtain ⟨x,hx⟩ := hx
  obtain ⟨v,hv,hk⟩ := kill_at u q hw z ha hc hl hm x
  have hv' := hv.trans hr
  refine ⟨v,hv',?_⟩
  rintro c ⟨_,hc'⟩
  rw [push_append]
  apply u.kill
  exact (name_eq.mp (he.trans hc'.symm) v hv').mp (hk b hb hx)

theorem name_width (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (ha : Y = A.fullImage a) (hc : A.StronglyConnected)
    (hl : w.length ≤ 2*H) (hm : 3 ≤ (cell A Y w y).card)
    (hr : n + a.length + w.length + a.length ≤ T)
    {L : ℕ} (loss : ∀ v, (v++a).length ≤ T → Y.card - (A.act Y (v++a)).card ≤ L)
    (i : Names n) :
    (carrier (Submodule.span ℚ (nameRows A a W U s T i))).card ≤ 2*(L+t*d) := by
  obtain ⟨v,hv,hkill⟩ := erase_name u q hw z (by rw [ha]) hc hl hm hr i
  have hY : A.act Y (v++a) ⊆ Y := by
    refine (A.act_subset_fullImage _ _).trans ((A.fullImage_append_subset v a).trans ?_)
    rw [ha]
  have h₁ := (A.loss_subset hY J).trans u.short.2.2
  have h₂ := loss v hv
  apply le_trans (few_killed (Y:=Y) (fun b hb => (mem_null.mp (hw hb.1.mem)).2) hkill)
  rw [DFA.act_append]
  omega

end Cerny.Four
