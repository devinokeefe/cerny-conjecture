module

public import Cerny.PhasePrivateColumn
public import Cerny.SelectorCap

/-!
# B.3.6. The exact price and length requirements of the private tests

For every terminal u the compression argument uses only the losses
through |u| plus two copies of the short horizon.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Lists

open Finset Game

variable {α : Type*} {n H j : ℕ} {A : DFA α (Fin n)} {d w : List α}
    {P E θ B : ℝ} {price : ℕ → ℝ}

def LossThrough (A : DFA α (Fin n)) (w : List α) (p : ℝ) (N : ℕ) : Prop :=
  ∀ v : List α, v.length ≤ N →
    (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p * v.length

def limit (n : ℕ) (θ : ℝ) := ⌊(n : ℝ) ^ (2 - 4 * θ)⌋₊

structure CompressionData (U : Budget A (A.fullImage w) d H j) (P E θ : ℝ) : Prop where
  nonneg : 0 ≤ P
  one : 1 ≤ E
  smallP : P ≤ (n : ℝ) ^ (θ / 200)
  smallE : E ≤ (n : ℝ) ^ (θ / 200)
  large : 23 ≤ (n : ℝ) ^ (θ / 200)
  pos : 0 ≤ θ
  short : U.J ≤ limit n θ
  d32 : A.CompressionWord (A.fullImage w) θ 32 d
  d180 : A.CompressionWord (A.fullImage w) θ 180 U.c
  cap32 : (n : ℝ) ^ ((32 + 1/10) * θ) ≤ U.N
  cap180 : (n : ℝ) ^ ((180 + 1/10) * θ) ≤ U.B
  origin : 1 + 21 * E ^ 2 ≤ U.B
  bad : 21 * E ^ 2 ≤ (A.rank w : ℝ) / 8

namespace CompressionData

variable {U : Budget A (A.fullImage w) d H j} (h : CompressionData U P E θ)

include h

lemma shorter {k : ℝ} (hk : 4 ≤ k) :
    ⌊(n : ℝ) ^ (2 - k * θ)⌋₊ ≤ limit n θ := by
  have hn : 1 ≤ (n : ℝ) := by
    have h' := A.card_pos
    rw [Fintype.card_fin] at h'
    exact_mod_cast h'
  exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hk h.pos) _))

theorem cap {u : List α} (hu : P / (n : ℝ) ^ 2 * u.length ≤ 21 * E ^ 2)
    (hl : LossThrough A w (P / (n : ℝ) ^ 2) (u.length + 2 * limit n θ)) :
    U.Cap u := by
  intro G hG y
  have hg := hG.trans h.short
  apply Nat.cast_le (α := ℝ) |>.mp
  refine le_trans (h.d32.priced h.pos (by norm_num) h.large h.nonneg h.smallP
    (by linarith [h.one]) h.smallE hg hu ?_ y) h.cap32
  intro v hv
  apply hl
  have hv' := hv.trans (h.shorter (by norm_num))
  rw [List.length_append, List.length_append]
  omega

/-- B.3.6.3. All estimates for the shifted terminal in Test I. -/
theorem test_one (g : Datum A (Origins A w) price E B)
    (hp : P / (n : ℝ) ^ 2 * g.terminal.length ≤ price g.terminal.length)
    (hl : LossThrough A w (P / (n : ℝ) ^ 2) (g.terminal.length + 2 * limit n θ)) :
    Nonempty (PrivateTest d H U.energy g) := by
  have hu := hp.trans g.affordable
  have hx := (hl g.terminal (Nat.le_add_right _ _)).trans hu
  apply U.private_test g (h.cap hu hl) _ (hx.trans h.bad)
  intro y
  apply Nat.cast_le (α := ℝ) |>.mp
  exact (A.hits_singleton_le_loss _ _ _).trans ((add_le_add_right hx 1).trans h.origin)

theorem final_cap (hw : P / (n : ℝ) ^ 2 * w.length ≤ 21 * E ^ 2)
    (hl : LossThrough A w (P / (n : ℝ) ^ 2) (w.length + 2 * limit n θ)) (y : Fin n) :
    (A.hits (A.fullImage U.c) w {y}).card ≤ U.B := by
  apply Nat.cast_le (α := ℝ) |>.mp
  have hcost (v : List α) (hv : v.length ≤ ⌊(n : ℝ) ^ (2 - 180 * θ)⌋₊) :
      (A.rank w : ℝ) - (A.act (A.fullImage w) (v ++ [] ++ w)).card ≤
        P / (n : ℝ) ^ 2 * (v ++ [] ++ w).length := by
    apply hl
    have hv' := hv.trans (h.shorter (by norm_num))
    rw [List.append_nil, List.length_append]
    omega
  have he := h.d180.priced h.pos (by norm_num) h.large h.nonneg h.smallP
    (by linarith [h.one]) h.smallE (G := []) (Nat.zero_le _) hw hcost y
  exact he.trans h.cap180

end CompressionData

end Cerny.Phase.Lists
