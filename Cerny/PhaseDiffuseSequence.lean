module

public import Cerny.PhaseDiffuseMixScale
public import Cerny.PhaseDiffuseInitial

/-!
# G21. Choosing a power margin on the common first chart
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Filter Stat Rowan

universe u

variable {S : Sequence.{u}} {a h ξ δ : ℝ} {n k : ℕ}

/-- Fast tests from the terminal price. The price word is never
appended to the realizations of the test. -/
theorem sparse_tests (D : S.ProfileDrop) (ha : 2 < a) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ᶠ i in atTop, ∃ F : Draw (S.Letter i),
      (∀ j, (F.word j).length ≤ powerBudget (S.n i) a) ∧
      SparseLaw (S.A i) F.law F.word (powerBudget (S.n i) ξ) ((S.n i:ℝ)^(-ξ)) := by
  obtain ⟨_, β, _, hb, hrec⟩ := D.record
  obtain ⟨ξ, hξ, ht⟩ := FastPair.eventually_local.{u} D.ζ_pos hb (sub_pos.mpr ha)
  rw [show 2 + (a - 2) = a by ring] at ht
  have hs : Tendsto (fun i => (S.n i:ℝ)^ξ) atTop atTop :=
    (tendsto_rpow_atTop hξ).comp S.size_tendsto
  have hx : D.ζ < D.profile.terminal := by linarith only [D.terminal_bounds.1, D.ζ_pos]
  refine ⟨ξ, hξ, ?_⟩
  filter_upwards [hrec, S.grows.eventually ht, hs.eventually (eventually_ge_atTop D.C),
    D.terminalRank.eventually (lt_mem_nhds hx)] with i h hs hC hd
  have hn := S.real_size_pos i
  apply hs _ _ ((S.A i).fullImage (D.terminalWord i)) h.1 h.2.1 h.2.2.1
    ((lt_div_iff₀ hn).mp hd).le
  intro v _
  apply ((D.terminalPrice i).loss_image v).trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Real.rpow_add hn, Real.rpow_neg hn.le, Real.rpow_two, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hC (sq_nonneg _)

section

open scoped Topology

theorem eventually_box (hk : 1 ≤ k) (hd : 0 < δ) (hu : 48 * δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, Box n k ((n:ℝ)^δ) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => Real.log n / (n:ℝ)^δ) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hd).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, ht.eventually (eventually_ge_atTop ((k:ℝ)^2)),
    ht.eventually (eventually_ge_atTop 128),
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/128))] with n hn h₁ h₂ h₃
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' := zero_lt_one.trans_le hp
  refine ⟨hn, hk, h₁, h₂, ?_, ?_⟩
  · linarith only [(div_lt_iff₀ (by positivity : 0 < (n:ℝ)^δ)).mp h₃]
  rw [← Real.rpow_mul_natCast hn'.le, Nat.cast_ofNat]
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
    (show δ * 48 ≤ 1 by linarith only [hu])

end

def defect (n : ℕ) (δ : ℝ) : ℕ := powerBudget n (1 - 48*δ)

theorem defect_le (hn : 0 < (n:ℝ)) (δ : ℝ) :
    (defect n δ:ℝ) ≤ (n:ℝ) / ((n:ℝ)^δ)^48 := by
  apply (Nat.floor_le (by positivity : 0 ≤ (n:ℝ)^(1-48*δ))).trans_eq
  rw [Real.rpow_sub hn, Real.rpow_one, ← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, mul_comm δ]

/-- Individual return horizon h, count horizon a, exponent slack δ. -/
structure Setup {ι : Type u} (A : DFA ι (Fin n)) (w : List ι) (G : Draw ι)
    (k : ℕ) (a h δ : ℝ) : Prop where
  positive : 0 < δ
  box : Box n k ((n:ℝ)^δ)
  route : Route A (A.fullImage w) G (powerBudget n h) (defect n δ) ((n:ℝ)^(-12:ℝ))
  thin : thinOn A (A.fullImage w) G (slots ((n:ℝ)^δ)) (peak ((n:ℝ)^δ))
  loss : ∀ v : List ι, v.length ≤ powerBudget n h →
    (A.fullImage w).card - (A.act (A.fullImage w) v).card ≤ defect n δ
  add : powerBudget n a + w.length ≤ powerBudget n h

end Cerny.Diffuse
