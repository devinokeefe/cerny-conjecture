module

public import Cerny.RecordsFourScale
public import Cerny.RecordsMarkStages

/-!
# Accounting for a fixed number of mixer words

The rank saving persists on the smaller image, with its own
cardinality in the denominator.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

open Filter
open scoped Topology

variable {S : Sequence.{u}} {ξ η : ℝ}

theorem Short.saving (h : Short A X (t*B) (t*d) w)
    (hn : 1 ≤ (n:ℝ)) (hη : 0 ≤ η) (hd : d*(n:ℝ)^ξ ≤ X.card)
    (ht : 2*(t+1:ℝ) ≤ (n:ℝ)^(ξ-η)) :
    ((↑(d + t*d):ℝ) * (n:ℝ)^η ≤ (A.act X w).card) := by
  have hv := Marker.rpow_factor (zero_lt_one.trans_le hn) ht
  have hm := (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg d)).trans hd
  have hl : (X.card : ℝ) ≤ (A.act X w).card + (t:ℝ)*d := by
    exact_mod_cast (show X.card ≤ (A.act X w).card + t*d by have := h.2.2; omega)
  have hl' := mul_le_mul_of_nonneg_left (Real.one_le_rpow hn hη)
    (by positivity : (0:ℝ) ≤ t*(d:ℝ))
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [hm,hl,hl',show (0:ℝ) ≤ d*(n:ℝ)^η by positivity]

theorem costs (hn : 1 ≤ (n:ℝ)) (hξ : 0 ≤ ξ) (hB : (B:ℝ) ≤ (n:ℝ)^(2-10*ξ))
    (ha : u.length ≤ powerBudget n (2-20*ξ))
    (ht : t + (1:ℝ) ≤ (n:ℝ)^((2-20*η)-(2-10*ξ))) :
    u.length + t*B ≤ powerBudget n (2-20*η) ∧
    (↑(B + t*B):ℝ) ≤ (n:ℝ)^(2-20*η) := by
  have hv := Marker.rpow_factor (zero_lt_one.trans_le hn) ht
  have hl : (u.length:ℝ) ≤ (n:ℝ)^(2-10*ξ) := by
    apply ((Nat.cast_le.mpr ha).trans (powerBudget_le _)).trans
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hξ])
  have hm := mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg t)
  constructor
  · apply Nat.le_floor
    rw [Nat.cast_add,Nat.cast_mul]
    linarith only [hl,hm,hv]
  rw [Nat.cast_add,Nat.cast_mul]
  linarith only [hB,hm,hv]

theorem select_refresh {X : (i : ℕ) → Finset (Fin (S.n i))}
    {G : (i : ℕ) → Draw (S.Letter i)} {B d : ℕ → ℕ} {ρ : ℕ → ℝ}
    (hξ : 0 < ξ) (hs : ξ ≤ 1/4)
    (hg : ∀ᶠ i in atTop, Route (S.A i) (X i) (G i) (B i) (d i) (ρ i) ∧
      d i * (S.n i:ℝ)^ξ ≤ (X i).card ∧ ρ i * (S.n i:ℝ)^4 ≤ 1) :
    ∃ (t : ℕ) (w : (i : ℕ) → List (S.Letter i)),
      ∀ᶠ i in atTop, Short (S.A i) (X i) (t*B i) (t*d i) (w i) ∧
        ∃ U, Refresh (S.A i) (X i) U (w i) (B i+t*B i) (ρ i) := by
  classical
  obtain ⟨t,ht⟩ := eventually_refresh S hξ hs
  let F (i : ℕ) (w : List (S.Letter i)) := Short (S.A i) (X i) (t*B i) (t*d i) w ∧
    ∃ U, Refresh (S.A i) (X i) U w (B i+t*B i) (ρ i)
  refine ⟨t,fun i => if h : ∃ w, F i w then h.choose else [],?_⟩
  filter_upwards [hg,ht] with i hi h
  obtain ⟨w,U,hw,hu,_⟩ := h _ _ _ _ _ hi.1 hi.2.1 hi.2.2
  have hex : ∃ w, F i w := ⟨w,hw,U,hu⟩
  simp only [dite_eq_left hex]
  exact hex.choose_spec

end Cerny.Four

