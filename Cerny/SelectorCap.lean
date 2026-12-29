module

public import Cerny.SelectorWord
public import Cerny.SelectorBudgets

/-!
# Case B, Part 3.3. Compression of priced histories

For each selected compression word, every continuation G u is allowed
when G fits the short budget and u costs at most 21 E². Only rank
losses along prefixes v G u with v in the compression budget enter
the proof. Those words can be restricted to a local pricing horizon.
-/

@[expose] public section

noncomputable section

open Filter Cerny.Selector

namespace DFA

universe u v

variable {ι : Type u} {σ : Type v} [DecidableEq σ] (A : DFA ι σ)

theorem hits_singleton_le_loss (R : Finset σ) (v : List ι) (p : σ) :
    ((A.hits R v {p}).card : ℝ) ≤ 1 + ((R.card : ℝ) - (A.act R v).card) := by
  have h := A.card_hits_add_card_act_le R {p} v []
  rw [List.append_nil, act_nil, Finset.card_singleton] at h
  rw [← add_sub_assoc, le_sub_iff_add_le, add_comm (1 : ℝ)]
  exact_mod_cast h

variable {n : ℕ} {θ j P E : ℝ}

theorem compression_gain_of_cost (hn : 1 ≤ (n : ℝ)) (hθ : 0 ≤ θ)
    (hlarge : 23 ≤ (n : ℝ) ^ (θ / 200))
    (hE : 0 ≤ E) (he : E ≤ (n : ℝ) ^ (θ / 200)) :
    2 + 21 * E ^ 2 ≤ (n : ℝ) ^ (θ / 40) := by
  have hn' := zero_lt_one.trans_le hn
  have hp := Real.one_le_rpow hn (by positivity : 0 ≤ θ / 200)
  have hs : 1 ≤ ((n : ℝ) ^ (θ / 200)) ^ 2 := one_le_pow₀ hp
  calc
    _ ≤ 23 * ((n : ℝ) ^ (θ / 200)) ^ 2 := by
      linarith only [hs, pow_le_pow_left₀ hE he 2]
    _ ≤ (n : ℝ) ^ (θ / 200) * ((n : ℝ) ^ (θ / 200)) ^ 2 :=
      mul_le_mul_of_nonneg_right hlarge (sq_nonneg _)
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hn'.le, ← Real.rpow_add hn']
      apply Real.rpow_le_rpow_of_exponent_le hn
      push_cast
      linarith

theorem short_price_of_scale (hn : 1 ≤ (n : ℝ)) (hθ : 0 ≤ θ) (hj : 4 ≤ j)
    (hlarge : 23 ≤ (n : ℝ) ^ (θ / 200))
    (hP : 0 ≤ P) (hp : P ≤ (n : ℝ) ^ (θ / 200))
    {v G : List ι} (hv : v.length ≤ ⌊(n : ℝ) ^ (2 - j * θ)⌋₊)
    (hg : G.length ≤ ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊) :
    P / (n : ℝ) ^ 2 * (v ++ G).length ≤ 1 := by
  have hn' := zero_lt_one.trans_le hn
  have hθ' : 4 * θ ≤ j * θ := mul_le_mul_of_nonneg_right hj hθ
  have hbound : ((v ++ G).length : ℝ) ≤ 2 * (n : ℝ) ^ (2 - 4 * θ) := by
    rw [List.length_append, Nat.cast_add, two_mul]
    exact add_le_add ((Nat.cast_le.mpr (hv.trans (budget_mono hn hθ'))).trans
      (Nat.floor_le (by positivity))) ((Nat.cast_le.mpr hg).trans (Nat.floor_le (by positivity)))
  apply (mul_le_mul_of_nonneg_left hbound (div_nonneg hP (sq_nonneg _))).trans
  have hm : 2 * P ≤ (n : ℝ) ^ (4 * θ) := by
    calc
      _ ≤ (n : ℝ) ^ (θ / 200) * (n : ℝ) ^ (θ / 200) :=
        mul_le_mul (by linarith only [hlarge]) hp hP (by positivity)
      _ ≤ _ := by
        rw [← Real.rpow_add hn']
        exact Real.rpow_le_rpow_of_exponent_le hn (by linarith only [hθ])
  rw [Real.rpow_sub hn', Real.rpow_two]
  field_simp
  linarith only [hm]

variable {D : DFA ι (Fin n)} {R : Finset (Fin n)} {d G u : List ι}

theorem CompressionWord.priced (h : D.CompressionWord R θ j d)
    (hθ : 0 ≤ θ) (hj : 4 ≤ j) (hlarge : 23 ≤ (n : ℝ) ^ (θ / 200))
    (hP : 0 ≤ P) (hp : P ≤ (n : ℝ) ^ (θ / 200))
    (hE : 0 ≤ E) (he : E ≤ (n : ℝ) ^ (θ / 200))
    (hg : G.length ≤ ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊)
    (hu : P / (n : ℝ) ^ 2 * u.length ≤ 21 * E ^ 2)
    (hloss : ∀ v : List ι, v.length ≤ ⌊(n : ℝ) ^ (2 - j * θ)⌋₊ →
      (R.card : ℝ) - (D.act R (v ++ G ++ u)).card ≤
        P / (n : ℝ) ^ 2 * (v ++ G ++ u).length) (p : Fin n) :
    ((D.hits (D.fullImage d) (G ++ u) {p}).card : ℝ) ≤ (n : ℝ) ^ ((j + 1 / 10) * θ) := by
  have hn : (1 : ℝ) ≤ n := by
    have hh := D.card_pos
    rw [Fintype.card_fin] at hh
    exact_mod_cast hh
  apply h.bound
  intro v hv
  rw [← List.append_assoc]
  apply (D.hits_singleton_le_loss _ _ _).trans
  apply le_trans _ (compression_gain_of_cost hn hθ hlarge hE he)
  have hvG := short_price_of_scale hn hθ hj hlarge hP hp hv hg
  have hcost := hloss v hv
  rw [List.length_append, Nat.cast_add, mul_add] at hcost
  linarith only [hcost, hu, hvG]

end DFA
