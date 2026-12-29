module

public import Cerny.RatioTwoCost
public import Cerny.PhaseDiffuseInitial

/-!
# Physical ratio two. Finite joint support bound on the first chart
-/

@[expose] public section
noncomputable section

namespace Cerny.RatioTwo

open Finset Diffuse Pulse Stat Weight

variable {ι : Type*} {n T D H K : ℕ} {A : DFA ι (Fin n)} {X Z : Finset (Fin n)}
    {p : Fin n → ℝ} {c M E r ρ : ℝ} {B u : List ι} {L : Finset (List ι)}
    {G : Draw ι}

theorem finite_sites (q : Calibration A (A.fullImage B) G X Z u p 2 c T M E)
    (g : Rowan.Route A (A.fullImage B) G H D ρ)
    (ht : Rowan.thinOn A (A.fullImage B) G 2 r)
    (hr : 0 ≤ r) (hK : K*r ≤ 1/2) (hL : ∀ v ∈ L, IsReturn B v ∧ v.length ≤ T) :
    ((sites A B X L K).card : ℝ) ≤ 2 * (M + 4*D + 2*L.card*E) := by
  obtain ⟨C,hh,hs,hl,hcap,_⟩ := initial_cells q.input g ht hr
  exact (small_sites q.positive q.floor q.zero q.inside (fun v hv => (hL v hv).1)
    hs (d := G.law) hcap hr hK).trans (mul_le_mul_of_nonneg_left
      (loss_mean q hh hl (fun v hv => (hL v hv).2)) (by norm_num))

end Cerny.RatioTwo
