module

public import Cerny.S2Mask
public import Cerny.PhaseAppendLoss
public import Cerny.RecordsObserve
public import Cerny.RecordsMargins

/-!
# S2. Lifting an initial graph to the selected physical image
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Window

open Cerny.Sparse

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ} (w : Window A α δ)

def Initial (S : List (List ι)) (c D κ : ℝ) : Prop :=
  let X := run w.f.program.G S
  let T := fun i => A.act (A.fullImage w.B) (X.word i)
  ∃ U ⊆ A.fullImage w.B, ((A.fullImage w.B \ U).card : ℝ) ≤ κ * n ∧
    ∀ x ∈ U, ((graph U X.law T c x).card : ℝ) ≤ D * w.d

def relativeRank (S : List (List ι)) : ℝ :=
  w.f.program.rank S / (A.rank w.B : ℝ)

/-- S2.29. The loss charge is zero at the empty word. Both degree
and co-occurrence constants are independent of τ. -/
theorem lift_mask {S : List (List ι)} {P c D κ τ η ε a : ℝ} {K₀ ℓ j : ℕ}
    (hs : A.Synchronizing)
    (ho : w.f.program.Optimal (P / (n : ℝ)^2) S)
    (hg : w.Initial S c D κ) (hm : w.Margins P τ η K₀ ℓ)
    (hP : 1 ≤ P) (hc : 0 < c) (hD : 0 < D) (hτ : 0 < τ) (ha : 0 < a)
    (hk : 4 ≤ (K₀ : ℝ) * τ)
    (hq : 0 < w.relativeRank S)
    (hqa : 4 * a ≤ w.relativeRank S * (1 - τ) - τ)
    (hqr : 1 / (j : ℝ) - ε ≤ w.relativeRank S * (1 - τ) - τ)
    (hmiss : κ * n * (((1 + τ) / w.relativeRank S) / (A.rank w.B : ℝ) +
        (n : ℝ)^(-12 : ℝ)) ≤ a) :
    Nonempty (Mask w j P (c * a) ((1 + D) / a) ε η) := by
  let L := (ℓ + 1) * w.b
  let E := (ℓ + 1) * w.d₀
  let p := P / (n : ℝ)^2
  let C := (L : ℝ) + 3 * w.b
  let K := (1 + p * C) / τ
  let X := run w.f.program.G S
  let T := fun i => A.act (A.fullImage w.B) (X.word i)
  obtain ⟨hn, hℓ, hsmall, hL, hE, hK, hcost, htotal⟩ := hm
  obtain ⟨U, -, hU, hgraph⟩ := hg
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n by simpa only [Fintype.card_fin] using A.card_pos)
  have hp : 0 < p := div_pos (by linarith only [hP]) (sq_pos_of_pos hn')
  have hm' : 1 + p * C ≤ τ * K := le_of_eq (by unfold K; field_simp)
  have hK' : 0 ≤ K := by unfold K C; positivity
  have ht : ∀ i, T i ⊆ A.fullImage w.B := w.f.program.run_returns ho.allows
  have hb : w.B.length ≤ w.b := w.f.selector_length
  have hlim : (L : ℝ) + 2 * K * (n : ℝ)^2 + C + w.b ≤ w.H := htotal
  have hroom (v : List ι) (hv : (v.length : ℝ) ≤ L + K * (n : ℝ)^2) :
      A.rank w.B - A.rank (v ++ w.B) ≤ w.d := by
    apply w.passes
    rw [List.length_append]
    apply le_trans (b := w.H) _ (by omega)
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    have hB : (w.B.length : ℝ) ≤ w.b := Nat.cast_le.mpr hb
    have hnK : 0 ≤ K * (n : ℝ)^2 := by positivity
    have hC : 0 ≤ C := by unfold C; positivity
    linarith only [hlim, hB, hv, hnK, hC]
  obtain ⟨h, Λ, hΛ, e, V, μ, z⟩ :=
    w.f.observe (w.f.append_loss ho hp.le) hp.le hτ hk hsmall hn hℓ hL
  have hsub := (mul_le_mul_of_nonneg_right hU
    (show 0 ≤ ((1 + τ) / w.relativeRank S) / (A.rank w.B : ℝ) +
        (n : ℝ)^(-12 : ℝ) by positivity)).trans hmiss
  obtain ⟨v, D', hv, _, hev, hloss⟩ :=
    full_chart z hs hp hτ hq hc ha hqa ht hgraph (by positivity) hm' hK hsub hroom
  have hcost' : (v.length : ℝ) ≤ (powerBudget n (2 + η) : ℝ) := hv.trans hcost
  have hlen : (v.length : ℝ) + w.B.length ≤ w.H :=
    (add_le_add hv (Nat.cast_le.mpr hb)).trans hlim
  refine ⟨⟨v, Nat.cast_le.mp hcost', by exact_mod_cast hlen, X.Ω × Λ,
    inferInstance, X.law.prod e, D', ?_, hloss⟩⟩
  refine ⟨fun x hx => hqr.trans (hev.single x hx), fun x hx => (hev.pairs x hx).trans ?_⟩
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ ha.le
  rw [add_mul (1 : ℝ) D, one_mul]
  exact add_le_add (Nat.cast_le.mpr hE) (le_refl (D * (w.d : ℝ)))

end Cerny.Stat.Window
