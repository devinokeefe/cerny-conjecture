module

public import Cerny.PhaseEnergy

/-!
# B.2. Optimal losses and pullback through a common word

The optimal loss is a supremum over unrestricted auxiliary vectors and
a single tangent parameter in [0,1]. Pulling a trial vector back through
an arbitrary map preserves the loss exactly, giving the comparison
for the supremum in the required direction.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Rows

variable {Ω R Q Q' : Type*} [Fintype Ω] [Fintype R] (M : Rows Ω R Q)

def attainable (t δ : ℝ) (b : Q → ℝ) : Set ℝ :=
  {r | ∃ (a : Q → ℝ) (u : ℝ), 0 ≤ u ∧ u ≤ 1 ∧ M.extra t δ b a u = r}

def optimum (t δ : ℝ) (b : Q → ℝ) : ℝ := sSup (M.attainable t δ b)

def gap (t δ : ℝ) (b a : Q → ℝ) (u : ℝ) : ℝ :=
  M.optimum t δ b - M.extra t δ b a u

variable {t δ u : ℝ} {b a : Q → ℝ}

lemma zero_attainable : 0 ∈ M.attainable t δ b :=
  ⟨0, 0, le_rfl, zero_le_one, M.extra_zero⟩

lemma attainable_upper (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    M.C b b ∈ upperBounds (M.attainable t δ b) := by
  rintro _ ⟨a, u, _, _, rfl⟩
  exact M.extra_le ht hδ

lemma optimum_nonneg (ht : 0 ≤ t) (hδ : 0 ≤ δ) : 0 ≤ M.optimum t δ b :=
  le_csSup ⟨_, M.attainable_upper ht hδ⟩ M.zero_attainable

lemma optimum_le (ht : 0 ≤ t) (hδ : 0 ≤ δ) : M.optimum t δ b ≤ M.C b b :=
  csSup_le ⟨0, M.zero_attainable⟩ (M.attainable_upper ht hδ)

lemma extra_le_optimum (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    M.extra t δ b a u ≤ M.optimum t δ b :=
  le_csSup ⟨_, M.attainable_upper ht hδ⟩ ⟨a, u, hu, hu', rfl⟩

lemma gap_nonneg (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    0 ≤ M.gap t δ b a u :=
  sub_nonneg.mpr (M.extra_le_optimum ht hδ hu hu')

lemma gap_valid (ht : 0 ≤ t) (hδ : 0 ≤ δ) : M.Gap t δ b a u (M.gap t δ b a u) := by
  intro a' u' h₀ h₁
  exact sub_le_sub (M.extra_le_optimum ht hδ h₀ h₁) le_rfl

/-- B.2.28. Approximate optimization at each fixed law and scale. -/
theorem exists_near_optimum (t δ : ℝ) (b : Q → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a u, 0 ≤ u ∧ u ≤ 1 ∧ M.gap t δ b a u < ε := by
  obtain ⟨r, ⟨a, u, hu, hu', rfl⟩, hr⟩ :=
    exists_lt_of_lt_csSup (s := M.attainable t δ b) ⟨0, M.zero_attainable⟩
      (sub_lt_self (M.optimum t δ b) hε)
  exact ⟨a, u, hu, hu', by unfold gap; linarith⟩

/-- Apply the same arbitrary map to all origins. -/
def push (g : Q → Q') : Rows Ω R Q' := ⟨M.law, fun ω r => g (M.X ω r)⟩

lemma push_C (g : Q → Q') (b a : Q' → ℝ) :
    (M.push g).C b a = M.C (b ∘ g) (a ∘ g) := rfl

lemma push_D (g : Q → Q') (b a : Q' → ℝ) :
    (M.push g).D b a = M.D (b ∘ g) (a ∘ g) := rfl

lemma push_extra (g : Q → Q') (b a : Q' → ℝ) :
    (M.push g).extra t δ b a u = M.extra t δ (b ∘ g) (a ∘ g) u := rfl

/-- B.2.29. Shift of a maximizing history versus prepending the shift to a
minimizing terminal. The latter permits all pullbacks of trial vectors. -/
theorem push_optimum (g : Q → Q') (b : Q' → ℝ) (ht : 0 ≤ t) (hδ : 0 ≤ δ) :
    (M.push g).optimum t δ b ≤ M.optimum t δ (b ∘ g) := by
  apply csSup_le ⟨0, (M.push g).zero_attainable⟩
  rintro _ ⟨a, u, hu, hu', rfl⟩
  rw [push_extra]
  exact M.extra_le_optimum ht hδ hu hu'

end Cerny.Phase.Rows
