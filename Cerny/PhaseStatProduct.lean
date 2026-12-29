module

public import Cerny.PhaseStatJoined
public import Cerny.PhaseStatNumeric

/-!
# S2. Product inequality for minimum expected rank

The direct previous comparison is applied to unconditional mean
counting rows. The samples on the terminal side are independent.
-/

@[expose] public section

namespace Cerny.Stat.Game

open Trial

variable {ι σ : Type*} [Fintype σ] [DecidableEq σ] {A : DFA ι σ}
    {R : Finset σ} {M : Game A R} {L₀ : ℕ}

/-- S2.10. Expected-rank (1), for arbitrary lengths at which the
minimum is attained by admissible independent draws. -/
theorem rank_product (hc : M.Comparison L₀) (a h : ℕ) :
    let L := 2 * a + L₀
    let h' := 2 * h + L
    M.r L - M.r h ≤ M.r h - M.r h' + 2 / M.r h * (M.r a - M.r h') ^ 2 := by
  intro L h'
  obtain ⟨X, hx, hxr⟩ := M.attained a
  obtain ⟨Z, hz, hzr⟩ := M.attained h
  obtain ⟨G, hg, htest⟩ := Trial.compare hc X Z
  obtain ⟨C⟩ := exists_collisions A R X Z
  have hu := M.returns hx
  have hv := M.returns hz
  have hw := M.returns hg
  have hs : a ≤ L := by unfold L; omega
  have ht : h ≤ h' := by unfold h'; omega
  have h₁ : M.r h' ≤ (Z.append X).imageRank A R :=
    M.comp_bound (M.append hz hx) (by unfold h' L; omega)
  have h₂ : M.r h' ≤ (Z.append (G.append (X.append Z))).imageRank A R :=
    M.comp_bound (M.append hz (M.append hg (M.append hx hz))) (by unfold h' L; omega)
  have h₃ : M.r L ≤ (X.append (G.append X)).imageRank A R :=
    M.comp_bound (M.append hx (M.append hg hx)) (by unfold L; omega)
  have h₄ : M.r h' ≤ ((Z.append X).append (G.append (X.append Z))).imageRank A R :=
    M.comp_bound (M.append (M.append hz hx) (M.append hg (M.append hx hz)))
      (by unfold h' L; omega)
  have hprod := htest C.D
  rw [hzr] at hprod
  refine product_numeric (u := (X.append Z).imageRank A R) (k := C.price)
    (M.pos h) (M.antitone ht) ((hu.append_le_right Z).trans_eq hzr)
    (M.antitone hs) (mass_nonneg _ _) ?_ (C.price_le.trans_eq hxr)
    ?_ ?_ ?_ hprod
  · apply FiniteLaw.mean_nonneg
    intro s
    exact Nat.cast_nonneg _
  · exact (add_le_add le_rfl h₁).trans_eq ((mass_missing A R X Z hv).trans hxr)
  · exact ((add_le_add le_rfl h₂).trans (C.hit_bound G)).trans_eq
      (congrArg (fun x => x + C.price) hzr)
  · exact ((add_le_add h₃ h₄).trans (C.joined_bound hu hw)).trans_eq
      (by rw [hzr])

end Cerny.Stat.Game
