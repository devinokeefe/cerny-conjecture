module

public import Cerny.PhaseDiffuseStage

/-!
# G6. Uniform approximate invariance by a bounded number of lazy updates
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Stat

variable {n D k L Q H J : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {u v : List ι} {π : Equiv.Perm (Fin n)}
    {G : Draw ι} {r ρ S a : ℝ} {M : Fin n → Fin n → ℝ}

def Invariant (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D H : ℕ)
    (M : Fin n → Fin n → ℝ) (E : ℝ) : Prop :=
  ∀ (v : List ι), v.length ≤ H → ∀ π, Completion A Y v π D → dist M (twist M π) ≤ E

theorem Stage.mono {L' Q' : ℕ} (s : Stage A Y u Z k G r L Q M) (hl : L ≤ L') (hq : Q ≤ Q') :
    Stage A Y u Z k G r L' Q' M := by
  obtain ⟨F, C, c, ht, hm⟩ := s.realize
  exact ⟨s.nonneg, s.peak, s.total, ⟨F,C,
    ⟨c.sub, c.size, fun i => (c.lost i).trans hq⟩, fun i => (ht i).trans hl, hm⟩⟩

theorem Stage.raise (s : Stage A Y u Z k G r L Q M) (ha : 0 ≤ a)
    (h : ¬ Invariant A Y D H M (4 * a * (k:ℝ)^2 * n)) :
    ∃ M', Stage A Y u Z k G r (L+H) (Q+2*D) M' ∧
      ent M + a^2 * (k:ℝ)^2 * n ≤ ent M' := by
  unfold Invariant at h
  push Not at h
  obtain ⟨v, hv, π, hp, hgap⟩ := h
  refine ⟨update M π, (s.step hp).mono (Nat.add_le_add le_rfl hv) le_rfl, ?_⟩
  linarith only [ent_gain s.nonneg π a, mul_le_mul_of_nonneg_left hgap.le ha,
    mul_le_mul_of_nonneg_left s.mass_bound (sq_nonneg a)]

theorem approximate (a₀ : Input A Y u Z k S) (g : Rowan.Route A Y G L D ρ)
    (ht : Rowan.thinOn A Y G k r) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : 0 ≤ a) (hn : 1 ≤ (n:ℝ)) (hk : 1 ≤ k)
    (hj : Real.log n + 1 < (J:ℝ) * a^2) (H : ℕ) :
    ∃ M, Stage A Y u Z k G r (J*H) (J*(2*D)+2*D) M ∧
      Invariant A Y D H M (4 * a * (k:ℝ)^2 * n) := by
  by_contra fail
  have hh (j : ℕ) (hle : j ≤ J) :
      ∃ M, Stage A Y u Z k G r (j*H) (j*(2*D)+2*D) M ∧
        (j:ℝ) * (a^2 * (k:ℝ)^2 * n) ≤ ent M := by
    induction j with
    | zero =>
      obtain ⟨M,s⟩ := Stage.initial a₀ g ht hr
      simp only [zero_mul, zero_add, Nat.cast_zero]
      exact ⟨M, s, ent_nonneg s.nonneg fun x y => (s.peak x y).trans hr'⟩
    | succ j ih =>
      have h₀ := (Nat.le_succ j).trans hle
      obtain ⟨M,s,hm⟩ := ih h₀
      have h : ¬ Invariant A Y D H M (4 * a * (k:ℝ)^2 * n) :=
        fun hi => fail ⟨M, s.mono (Nat.mul_le_mul_right _ h₀)
          (Nat.add_le_add (Nat.mul_le_mul_right _ h₀) le_rfl), hi⟩
      obtain ⟨M',s',hm'⟩ := s.raise ha h
      rw [Nat.succ_mul, Nat.succ_mul, Nat.cast_succ, add_mul, one_mul]
      exact ⟨M', s', (add_le_add hm le_rfl).trans hm'⟩
  obtain ⟨M,s,hm⟩ := hh J le_rfl
  have hn₀ := zero_lt_one.trans_le hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  have hgap := mul_lt_mul_of_pos_right hj
    (by positivity : 0 < (k:ℝ)^2 * n)
  have hm' := ent_upper hn₀ s.nonneg
  have hle := mul_le_mul_of_nonneg_right s.mass_bound (Real.log_nonneg hn)
  have hc : (n:ℝ) ≤ (k:ℝ)^2 * n :=
    le_mul_of_one_le_left hn₀.le (one_le_pow₀ hk')
  linarith only [hm, hgap, hm', hle, hc]

end Cerny.Diffuse
