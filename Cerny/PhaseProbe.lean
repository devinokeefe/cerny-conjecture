module

public import Cerny.PhaseTrial

/-!
# B.4. Simultaneous tests with controlled variation
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset Real Sampling

variable {m : ℕ} {T α Q : Type*} [DecidableEq Q] [Fintype Q]
    {A : DFA α Q} {F : Finset (Q → Q)} {G : Trial A T F} {D : ℝ}

/-- A column test whose value may depend on the suffix from r onward.
All observations include a fixed terminal word u. -/
structure Probe (G : Trial A T F) (m : ℕ) (D : ℝ) where
  r : ℕ
  bound : r ≤ m
  u : List α
  J : (Fin m → F) → Pattern m T → Q → ℝ
  secure : G.Secure m u
  suffix : Trial.SuffixOnly r J
  energy : ∀ s p, ∑ y, J s p y ^ 2 ≤ D

def Probe.value (E : Probe G m D) := G.observe E.u E.J

def Probe.Steady (E : Probe G m D) (δ : ℝ) (s : Fin m → F) : Prop :=
  ∀ p q, Same p q → (∀ l : Fin m, E.r ≤ l.val → p l = q l) →
    |E.value s p - E.value s q| ≤ m * (2 * δ)

variable {W : Type*} [Fintype W] [Fintype T]

abbrev Requests (E : W → Probe G m D) :=
  {x : W × Fin m × Pattern m T × T // x.2.1.val < (E x.1).r}

/-- B.4.39. All probes, schedules and choices in a fixed test suite.
No count over the collection of possible public data is needed. -/
theorem probes [Nonempty F] (E : W → Probe G m D)
    {K L δ : ℝ} (h : Stable K F)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hgap : 4 * K * D * (1 + L) < δ ^ 2)
    (hcard : Fintype.card (W × Fin m × Pattern m T × T) * (4 * exp (-L)) ≤
      (1 / 4 : ℝ)) :
    Rare (fun s => ¬ ∀ w, (E w).Steady δ s) (1 / 4) := by
  let i (x : Requests E) := x.val.2.1
  let a (c : Bool) (x : Requests E) (s : Fin m → F) :=
    (E x.val.1).value s (put x.val.2.2.1 (i x) x.val.2.2.2 c)
  have hv (x : Requests E) : Varies G.ρ (i x) D (a false x) (a true x) :=
    G.varies (E x.val.1).secure (E x.val.1).suffix (E x.val.1).energy _ x.property _ _
  have hc : Fintype.card (Requests E) ≤ Fintype.card (W × Fin m × Pattern m T × T) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have hb := h.menu hK hD hδ hgap hv
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)).trans hcard)
  refine hb.mono ?_ le_rfl
  intro s hfail hslot
  apply hfail
  intro w p q hs he
  calc
    _ ≤ (E w).r * (2 * δ) := by
      apply telescope (by positivity) (E w).bound _ hs he
      exact fun l hl v d => hslot ⟨(w,l,v,d),hl⟩
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (E w).bound) (by positivity)

end Cerny.Phase.Game
