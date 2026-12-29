module

public import Cerny.PhaseModelGame
public import Cerny.ChartLazy

/-!
# A fair coin testing the conditional entropy saddle

Putting the hidden coin into either word exposes one of the conditional
entropy gains. The gain from that side alone suffices to bound its mean
total variation. Both tests use the same pair of independent laws.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open FiniteLaw
open scoped Classical

variable {I J σ : Type*} [Fintype I] [Fintype J] [Fintype σ]

private lemma fair_gain (p : FiniteLaw I) (O : Bool → I → σ)
    {c : ℝ} (hc : 0 ≤ c) :
    fairCoin.mean (fun b => (p.transport (O b)).entropy) +
      c/2 * (p.transport (O false)).lone (p.transport (O true)) ≤
      ((fairCoin.prod p).transport (fun t => O t.1 t.2)).entropy + c^2 := by
  let P := fun b => p.transport (O b)
  let m := fairCoin.mixture P
  have he : m.entropy =
      ((fairCoin.prod p).transport (fun t => O t.1 t.2)).entropy := by
    simp only [m, P, entropy, wt_mixture, wt_transport, mean_prod]
  rw [← he]
  refine le_trans ?_ (fairCoin.entropy_mixture_gain P c)
  refine add_le_add le_rfl ?_
  rw [mean_fairCoin]
  have h := (P false).lone_triangle m (P true)
  rw [m.lone_comm (P true)] at h
  change c/2 * (P false).lone (P true) ≤ _
  linarith only [mul_le_mul_of_nonneg_left h hc]

private lemma reveal (O : Bool → I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J)
    {c : ℝ} (hc : 0 ≤ c) :
    fairCoin.mean (fun b => game (O b) p q) +
      c/2 * p.mean (fun i =>
        (q.transport (O false i)).lone (q.transport (O true i))) ≤
    game (fun i t => O t.1 i t.2) p (fairCoin.prod q) + c^2 := by
  have h := p.mean_mono fun i => fair_gain q (fun b => O b i) hc
  rw [mean_add, mul_mean, mean_add, mean_const, p.mean_comm fairCoin] at h
  simp only [game, mean_prod, mean_sub]
  linarith only [h]

def gain (O : Bool → I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J) : ℝ :=
  game (fun i t => O t.1 i t.2) p (fairCoin.prod q) -
    game (fun t j => O t.1 t.2 j) (fairCoin.prod p) q

private lemma gain_left (O : Bool → I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J)
    {ε : ℝ} (hε : 0 < ε) (h : gain O p q < ε^2 / 32) :
    p.mean (fun i => (q.transport (O false i)).lone (q.transport (O true i))) ≤ ε := by
  have hl := reveal O p q (show 0 ≤ ε/4 by positivity)
  have hr := reveal (fun b j i => O b i j) q p (le_refl (0:ℝ))
  rw [mean_fairCoin, zero_div, zero_mul, add_zero,
    game_flip (O true), game_flip (O false),
    game_flip (fun t j => O t.1 t.2 j) (fairCoin.prod p) q] at hr
  rw [mean_fairCoin] at hl
  unfold gain at h
  by_contra! hn
  linarith only [hl,hr,h,mul_lt_mul_of_pos_left hn hε,sq_nonneg ε]

theorem gain_bound (O : Bool → I → J → σ) (p : FiniteLaw I) (q : FiniteLaw J)
    {ε : ℝ} (hε : 0 < ε) (h : gain O p q < ε^2 / 32) :
    p.mean (fun i => (q.transport (O false i)).lone (q.transport (O true i))) ≤ ε ∧
    q.mean (fun j => (p.transport (fun i => O false i j)).lone
      (p.transport (fun i => O true i j))) ≤ ε := by
  refine ⟨gain_left O p q hε h, gain_left (fun b j i => O b i j) q p hε ?_⟩
  unfold gain at *
  rw [game_flip (fun t j => O t.1 t.2 j) (fairCoin.prod p) q,game_flip (fun i t => O t.1 i t.2) p (fairCoin.prod q)]
  linarith only [h]

end Cerny.Model
