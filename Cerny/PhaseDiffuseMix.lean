module

public import Cerny.PhaseDiffuseInput
public import Cerny.ChartReturn

/-!
# G19. A one-point mixer with simultaneous sparse tests on the first chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Stat Rowan

variable {n H U D L C : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {w : List ι} {F : Draw ι} {ρ ε : ℝ}

theorem sparse_route (hm : HasMixer A U ρ)
    (hw : w.length ≤ U) (hf : ∀ i, (F.word i).length ≤ U)
    (hu : 4 * U ≤ H)
    (hl : ∀ v : List ι, v.length ≤ H →
      (A.fullImage w).card - (A.act (A.fullImage w) v).card ≤ D)
    (hC : 0 < C) (hs : SparseLaw A F.law F.word (L*C) ε) :
    ∃ G : Draw ι, Route A (A.fullImage w) G H D ρ ∧
      thinOn A (A.fullImage w) G L
        (ε + (ρ + (2 * D + (n / (C : ℝ) + D)) / A.rank w)) := by
  obtain ⟨Ω, hΩ, p, W, hW, hp⟩ := hm
  let G : Draw ι := ⟨Ω, hΩ, p, fun i => W i ++ w⟩
  have hg (i : G.Ω) : (G.word i).length ≤ 2 * U := by
    change (W i ++ w).length ≤ _
    rw [List.length_append, two_mul]
    exact Nat.add_le_add (hW i) hw
  have g : Route A (A.fullImage w) G (2*U) D ρ :=
    ⟨A.fullImage_nonempty _, fun i => (A.act_subset_fullImage _ _).trans
      (A.fullImage_append_subset (W i) w), hg, fun i => hl _ ((hg i).trans (by omega)), hp.suffix w⟩
  have ht (i : F.Ω) : (F.word i ++ w).length ≤ H := by
    rw [List.length_append]
    have := hf i
    omega
  have hs' := g.thin (F := F) (w := w) (fun i => hl _ (ht i)) hC hs
  have hc (i : G.Ω × F.Ω) : (G.word i.1 ++ F.word i.2 ++ w).length ≤ H := by
    rw [List.length_append, List.length_append]
    have h₁ := hg i.1
    have h₂ := hf i.2
    omega
  refine ⟨routePair G F w, ⟨A.fullImage_nonempty _, ?_, hc,
    fun i => hl _ (hc i), (g.mix.append F.law F.word).suffix w⟩, hs'⟩
  intro i
  exact (A.act_subset_fullImage _ _).trans
    (A.fullImage_append_subset (G.word i.1 ++ F.word i.2) w)

end Cerny.Diffuse
