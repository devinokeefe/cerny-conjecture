module

public import Cerny.PhaseInstall
public import Cerny.PhaseSetup

/-!
# B.4. Finite count bound

This theorem names the budget inequalities individually and assumes
precisely the prior, menu and two private-column tests to be supplied
by the other parts. All algorithmic choices, including the paired
sampling law and the successful schedule, are internal.
-/

@[expose] public section

namespace Cerny.Phase.Game

open Sampling Real

variable {n m k H L j W Z N : ℕ} {α : Type*} {A : DFA α (Fin n)}
    {w d b : List α} {p : Fin n} {D E B δ K U M R V : ℝ} {price : ℕ → ℝ}

/-- B.4.46. An explicit bound on the entire short transformation family. -/
theorem finite_count (menu : A.HitMenu b p)
    (hL : 2 * n + N + b.length ≤ L)
    (hlen : m * L ≤ W) (hd : d.length ≤ H) (hr : j < A.rank w)
    (hP : A.Protected (A.fullImage w) (H + m * L))
    (hs : A.Protected (A.fullImage w) (W + Z + d.length))
    (hp : A.Private (A.fullImage b) p (H + m * L + Z))
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hgap : 4 * K * D * (1 + U) < δ ^ 2)
    (hc₁ : MenuBudget (Fin m) m (Buttons menu) U)
    (hc₂ : MenuBudget (BoundedSets (Fin n) j × Fin n) m (Buttons menu) U)
    (hR : 200 ≤ R) (hj : 1 ≤ (j : ℝ)) (hj' : (j : ℝ) ≤ R)
    (hk : R ^ 40 ≤ (k : ℝ)) (hlog : log (n + 1 : ℝ) ≤ R ^ 2)
    (hV : V ≤ R ^ 34) (hM : 2 * M + j * (m * (2 * δ)) < (j : ℝ) / 3)
    (hm : k * j ≤ m) (hsmall : m * (2 * δ) < 1)
    (hz : 2 * B ≤ Z)
    (hprior : PriorEstimate (record A w W price E B) V)
    (single : ∀ g : Datum A (Origins A w) price E B, Nonempty (PrivateTest d H D g))
    (group : Nonempty (GroupTest A (A.fullImage w) d H j W D M)) :
    K * log (A.shortMaps N).card ≤ (n : ℝ) * log n := by
  classical
  have : Nonempty (Fin n) := ⟨A.start⟩
  by_contra! hbad
  obtain ⟨F, hF, hcard, h⟩ := exists_stable (K := K) (A.shortMaps_nonempty N)
    (by simpa only [Fintype.card_fin] using hbad)
  have : Nonempty F := (Finset.card_pos.mp (show 0 < F.card by omega)).to_subtype
  obtain ⟨ρ, hρ⟩ := exists_derangement F (by simpa using hcard)
  choose v hv he using fun x : F => A.mem_shortMaps.mp (hF x.property)
  have he' (x : F) (y : Fin n) : A.evalFrom y (v x) = x.val y := congrFun (he x) y
  obtain ⟨X⟩ := install_frame menu ρ hρ v he' (fun x => by
    rw [Fintype.card_fin]
    have := hv x
    omega) hr hlen hd hP hs hp
  exact X.contradiction h hK hD hδ hgap hc₁ hc₂ hR hj hj' hk
    (by simpa only [Fintype.card_fin] using hlog) hV hM hm hsmall hz hprior single group

end Cerny.Phase.Game
