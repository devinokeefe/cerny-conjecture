module

public import Cerny.FourDouble
public import Cerny.RecordsLength

/-!
# Selector pulses (29). Death of all primitive rows through one label

A single merger of at least three labels suffices. Route the requested
label into the merger, use exact cancellation and return to the chart.
All rows through the requested label enter the small subspace.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Diffuse
open scoped Classical

variable {n B H d t s T : ℕ} {ι : Type*}
    {A : DFA ι (Fin n)} {a J D v w : List ι} {Y : Finset (Fin n)}
    {U W : Submodule ℚ (Fin n → ℚ)} {x y : Fin n}

theorem kill_at (u : Detector A Y a W U J B d t)
    (q : Generated W U s) (hw : W ≤ null ℚ A Y D) (z : Cancels A Y D H)
    (ha : Y ⊆ A.fullImage a) (hc : A.StronglyConnected)
    (hl : w.length ≤ 2*H) (hm : 3 ≤ (cell A Y w y).card) (x : Fin n) :
    ∃ v, (v++a).length ≤ n + a.length + w.length + a.length ∧
      ∀ b, Primitive W U s b → b x ≠ 0 → push ℚ A (v++a) b ∈ U := by
  obtain ⟨r,hr⟩ := card_pos.mp ((show 0 < 3 by norm_num).trans_le hm)
  obtain ⟨hY,hry⟩ := mem_filter.mp hr
  obtain ⟨p,hp⟩ := A.mem_fullImage.mp (ha hY)
  obtain ⟨v,hv,hn⟩ := hc.short_route x p
  rw [Fintype.card_fin] at hn
  have he : A.evalFrom x (v++a) = r := by rw [DFA.evalFrom_of_append,hv,hp]
  refine ⟨v++a++w,by simp only [List.length_append]; omega,?_⟩
  intro b hb hx
  rw [List.append_assoc (v++a),push_append (v++a)]
  let c := push ℚ A (v++a) b
  change push ℚ A (w++a) c ∈ U
  have hW : c ∈ W := u.stable v b hb.mem
  by_cases hU : c ∈ U
  · exact u.maximal.stable w c hU
  have hP : Primitive W U s c := hb.survive q hW hU
  have hnz : c r ≠ 0 := by
    rw [← he]
    exact (hb.at_image hP hx).trans_ne hx
  by_contra h
  have hP' := hP.survive q (u.stable w c hW) h
  have hne : push ℚ A w c (A.evalFrom r w) ≠ 0 := (hP.at_prefix hP' hnz).trans_ne hnz
  rw [hry] at hne
  exact hne (z.rat (hw hW) hl hm)

/-- All rows annihilated by g live on at most twice the rank loss. -/
theorem few_killed {R : Type*} [Field R] {S : Set (Fin n → R)}
    (hw : ∀ b ∈ S, supp b ⊆ Y) (h : ∀ b ∈ S, push R A w b = 0) :
    (carrier (Submodule.span R S)).card ≤ 2*(Y.card - (A.act Y w).card) := by
  obtain ⟨I,hI,hg⟩ := remove_bad_origins Y ∅ (fun z => A.evalFrom z w)
  have hi : carrier (Submodule.span R S) ⊆ I := by
    intro x hx
    obtain ⟨b,hb,he⟩ := carrier_span.mp hx
    by_contra h'
    have h₁ := push_unique (hw b hb) (hg x (hw b hb (mem_supp.mpr he)) h').1
    rw [h b hb, Pi.zero_apply] at h₁
    exact he h₁.symm
  exact (card_le_card hi).trans (by simpa only [DFA.act,card_empty,add_zero] using hI)

end Cerny.Four
