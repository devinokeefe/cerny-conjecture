module

public import Cerny.ModelDisplay
public import Cerny.ModelProjected
public import Cerny.ModelPush

/-!
# Common linear model (56). Interpolation across all exposed tests

The combined display is pulled forward only along the hidden prefix.
Injectivity there follows from a single exposed array. Coefficients are
masked to the image of retained origins before use on the original space.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset Stat
open scoped Classical

variable {n J : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y S I : Finset (Fin n)} {u w : List ι} {x : Fin n}
    {W U : Submodule ℚ (Fin n → ℚ)} {C e : ℝ}

theorem read_all (A : DFA ι (Fin n)) (h : finrank ℚ U ≤ projRank U I) (x : Fin n) :
    ∃ c : Coef I, ∀ b ∈ U, ∑ t : I, c t * b t.val = b x := by
  have hl : finrank ℚ ↥(⊤ : Submodule ℚ (Feature U)) ≤
      finrank ℚ (LinearMap.range (read A U I [])) := by
    apply le_trans _ (read_rank A U I [])
    simpa [Feature] using h
  have he := Submodule.eq_of_le_of_finrank_le le_top hl
  have hh : coord U x ∈ LinearMap.range (read A U I []) := he.symm ▸ Submodule.mem_top
  obtain ⟨c,hc⟩ := hh
  refine ⟨c,fun b hb => ?_⟩
  simpa using (read_evaluated (A:=A) (w:=[]) c (⟨b,hb⟩:U)).symm.trans
    (congrArg (fun F : Feature U => F ⟨b,hb⟩) hc)

theorem Display.injective {w : Fin (J+1) → List ι}
    (hs : Display W Y C e (fun j => obs A Y (u ++ w j)) S) :
    Set.InjOn (fun x => A.evalFrom x u) ↑S := by
  intro x hx y hy hh
  apply hs.unique 0 y hy x (hs.inside hx)
  simpa only [extend,dite_eq_left (hs.inside hx),dite_eq_left (hs.inside hy),
    obs,DFA.evalFrom_of_append] using congrArg (fun z => A.evalFrom z (w 0)) hh

theorem push_pull (hs : S ⊆ Y) (hi : Set.InjOn (fun x => A.evalFrom x u) ↑S)
    (w : List ι) (b : Fin n → ℚ) (x : Fin n) :
    push ℚ A u (pull S (extend Y (obs A Y (u ++ w))) b) x =
      if x ∈ A.act S u then b (A.evalFrom x w) else 0 := by
  have hb : supp (pull S (extend Y (obs A Y (u ++ w))) b) ⊆ S :=
    supp_sub.mpr fun x hx => by simp [hx]
  by_cases hx : x ∈ A.act S u
  · rw [ite_eq_left hx]
    obtain ⟨y,hy,rfl⟩ := A.mem_act.mp hx
    have hu : UniqueOrigin S (fun y => A.evalFrom y u) y := fun z hz he => hi hz hy he
    rw [push_unique hb hu]
    simp [hy,extend,hs hy,obs,DFA.evalFrom_of_append]
  rw [ite_eq_right hx]
  exact supp_sub.mp (supp_push (A:=A) hb u) x hx

theorem fit_of_projection {w : Fin J → List ι}
    (hs : S ⊆ Y) (hi : Set.InjOn (fun x => A.evalFrom x u) ↑S)
    (hu : ∀ j, ∀ b ∈ W, pull S (extend Y (obs A Y (u ++ w j))) b ∈ U)
    (hx : x ∈ A.act S u)
    (hp : finrank ℚ (U.map (push ℚ A u)) ≤ projRank (U.map (push ℚ A u)) I) :
    Fits A W I w x := by
  obtain ⟨c,hc⟩ := read_all A hp x
  refine ⟨fun t => if t.val ∈ A.act S u then c t else 0,?_⟩
  intro j
  apply LinearMap.ext
  intro b
  have hz := hc _ ⟨_,hu j b.val b.property,rfl⟩
  simp only [push_pull hs hi,hx,ite_true] at hz
  rw [read_evaluated,coord_apply,← hz]
  apply sum_congr rfl
  intro t _
  by_cases ht : t.val ∈ A.act S u <;> simp [ht]

theorem Frame.fit [NeZero n] {H d M : ℕ} {a : List ι} {L R : Draw ι} {α ε : ℝ}
    (f : Frame A Y a W L R H d C α ε) {w : Fin (J+1) → List ι}
    (hs : Display W Y C e (fun j => obs A Y (u ++ w j)) S)
    (hx : x ∈ A.act S u) :
    (sampling n M).prob (fun z => ¬ Fits A W (univ.image z) w x) ≤ rate C W M := by
  obtain ⟨U,hu,hd,ht⟩ := hs.space
  have hp : carrier (U.map (push ℚ A u)) ⊆ univ.image id := by simp
  have hD := dense_push hu hs.injective (mul_nonneg (by norm_num) f.density_pos.le) hd
  apply le_trans _ (f.sample id M hp hD)
  apply FiniteLaw.prob_mono
  intro z hz
  exact lt_of_not_ge (fun he => hz (fit_of_projection hs.inside hs.injective ht hx he))

end Cerny.Model
