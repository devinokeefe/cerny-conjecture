module

public import Cerny.RecordsStopSelector
public import Cerny.RecordsPrice

/-!
# Common selector. Power parameters on one finite chart
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


structure SelectorScale (n : ℕ) (α θ ξ : ℝ) : Prop where
  large : 2 ≤ n
  big : 1000 ≤ (n:ℝ)^θ
  dense : 1000 ≤ (n:ℝ)^θ * α
  small : θ ≤ 1/100
  margin : 8*θ ≤ ξ
  pos : 0 < θ
  route : 13 * Nat.clog 2 n * n^2 ≤ powerBudget n (2+1/4)

namespace SelectorScale

variable {α θ ξ : ℝ} (s : SelectorScale n α θ ξ)
include s

theorem n1 : 1 ≤ (n:ℝ) := by exact_mod_cast (by have := s.large; omega : 1 ≤ n)
theorem np : 0 < (n:ℝ) := zero_lt_one.trans_le s.n1
theorem r1 : 1 ≤ (n:ℝ)^θ := by linarith only [s.big]
theorem rp : 0 < (n:ℝ)^θ := zero_lt_one.trans_le s.r1

theorem reserve {m : ℕ} (hm : α*n ≤ m) (hu : m ≤ n) :
    Reserve n m ((n:ℝ)^θ) where
  big := s.big
  dense := calc
    _ ≤ (n:ℝ)^θ * α * n := mul_le_mul_of_nonneg_right s.dense s.np.le
    _ = (n:ℝ)^θ * (α*n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hm s.rp.le
  size := hu
  pos := by have := s.large; omega

theorem price :
    (n:ℝ)^(-2+θ) = (n:ℝ)^θ / (n:ℝ)^2 := by
  rw [show -2+θ = θ-2 by ring, Real.rpow_sub s.np, Real.rpow_two]

theorem duration :
    (n:ℝ)^(3-4*θ) = (n:ℝ)^3 / ((n:ℝ)^θ)^4 := by
  rw [Real.rpow_sub s.np, ← Real.rpow_mul_natCast s.np.le,
    show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num [mul_comm]

theorem short {a : ℕ} (ha : a ≤ powerBudget n (2+1/4)) :
    (a:ℝ) ≤ (n:ℝ)^3 / ((n:ℝ)^θ)^4 := by
  rw [← s.duration]
  apply (Nat.cast_le.mpr ha).trans
  exact (Nat.floor_le (by have := s.np; positivity)).trans
    (Real.rpow_le_rpow_of_exponent_le s.n1 (by linarith only [s.small]))

theorem mixing :
    (n:ℝ)^(-12:ℝ) ≤ 1/((n:ℝ)^θ)^2 := by
  rw [← Real.rpow_mul_natCast s.np.le, one_div, ← Real.rpow_neg s.np.le]
  apply Real.rpow_le_rpow_of_exponent_le s.n1
  norm_num
  linarith only [s.small]

theorem capacity :
    2 * ⌈((n:ℝ)^θ)^4⌉₊ * ⌈(n:ℝ)^θ⌉₊ ≤ powerBudget n ξ := by
  let r := (n:ℝ)^θ
  have hr : 1 ≤ r := s.r1
  have h : 8 ≤ r := by dsimp [r]; linarith only [s.big]
  have h' : (⌈r^4⌉₊:ℝ) ≤ 2*r^4 := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ r^4),one_le_pow₀ hr (n:=4)]
  have h'' : (⌈r⌉₊:ℝ) ≤ 2*r := by
    linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ r),hr]
  apply Nat.le_floor
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ 2 * (2*r^4) * (2*r) := by gcongr
    _ = 8 * r^5 := by ring
    _ ≤ r^3 * r^5 := mul_le_mul_of_nonneg_right
      (h.trans (le_self_pow₀ hr (by decide))) (by positivity)
    _ = r^8 := by ring
    _ ≤ _ := by
      dsimp only [r]
      rw [← Real.rpow_mul_natCast s.np.le]
      apply Real.rpow_le_rpow_of_exponent_le s.n1
      norm_num
      linarith only [s.margin]

theorem sparse (h : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ)^(-ξ))) :
    SparseLaw A F.law F.word (2*⌈((n:ℝ)^θ)^4⌉₊*⌈(n:ℝ)^θ⌉₊) (1/(n:ℝ)^θ) := by
  intro x y S hS
  apply (h x y S fun i => (hS i).trans s.capacity).trans
  rw [one_div, ← Real.rpow_neg s.np.le]
  apply Real.rpow_le_rpow_of_exponent_le s.n1
  linarith only [s.margin,s.pos]

theorem length :
    11 * ((n:ℝ)^3 / ((n:ℝ)^θ)^2) ≤ (n:ℝ)^(3-θ) := by
  have hn := s.np
  have hr := s.rp
  rw [Real.rpow_sub hn, show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  field_simp
  linarith only [s.big]

theorem selector {b : List ι} {K : ℕ} {β : ℝ}
    (hc : A.StronglyConnected) (hs : A.Synchronizing)
    (hl : A.LargeCongruences β) (hk : (K:ℝ) < β*n)
    (hm : α*n ≤ A.rank b)
    (hp : A.PriceMinimizer ((n:ℝ)^(-2+θ)) b)
    (hb : (b.length : ℝ) ≤ (n:ℝ)^(3-4*θ))
    (hF : ∀ j, (F.word j).length ≤ powerBudget n (2+1/4))
    (h : SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ)^(-ξ))) :
    ∃ w : List ι, Universal A w K ∧ (w.length : ℝ) ≤ (n:ℝ)^(3-θ) ∧
      (A.rank w : ℝ) ≤ A.rank b ∧ (A.rank b : ℝ) - A.rank w ≤ 11*(n/(n:ℝ)^θ) := by
  have z := s.reserve hm ((A.rank_le_card _).trans_eq (Fintype.card_fin n))
  rw [s.price] at hp
  rw [s.duration] at hb
  obtain ⟨w,hw,ht,hh⟩ := z.selector hc hs hl hk hp.loss_image hb (s.short s.route)
    (Scale.route_mixer hc s.large) s.mixing (fun j => s.short (hF j)) (s.sparse h)
  exact ⟨w,hw,ht.trans s.length,hh⟩

end SelectorScale

end Cerny.Rowan
