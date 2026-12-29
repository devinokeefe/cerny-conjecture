module

public import Cerny.RecordsStopPowers
public import Cerny.RecordsDrop

/-!
# Common selector. Last-open-plateau density and length

The finite sparse-law statement enters only through AccessPair below.
Its cost exponent is fixed at 2 + 1/4.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}


open Filter
open scoped Topology

def AccessPair (α β ξ : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (ι : Type u) [Fintype ι] (A : DFA ι (Fin n))
    (R : Finset (Fin n)), A.StronglyConnected → A.Synchronizing →
    A.LargeCongruences β → α*n ≤ R.card →
    (∀ v : List ι, (R.card : ℝ) - (A.act R v).card ≤ (n:ℝ)^(-2+ξ) * v.length) →
    ∃ F : Draw ι, (∀ j, (F.word j).length ≤ powerBudget n (2+1/4)) ∧
      SparseLaw A F.law F.word (powerBudget n ξ) ((n:ℝ)^(-ξ))

structure Selector (S : Sequence.{u}) (x : ℝ) where
  θ : ℝ
  positive : 0 < θ
  D : (i : ℕ) → List (S.Letter i)
  density : Tendsto (fun i => S.wordDensity i (D i)) atTop (𝓝 x)
  length : ∀ᶠ i in atTop, ((D i).length : ℝ) ≤ (S.n i : ℝ)^(3-θ)
  tests : ∀ K : ℕ, ∀ᶠ i in atTop, Universal (S.A i) (D i) K

theorem Universal.mono {b : List ι} {K L : ℕ} (h : Universal A b K)
    (hk : L ≤ K) : Universal A b L := by
  intro t y hy hl
  exact h t y hy (hl.trans hk)

variable {S : Sequence.{u}} {x θ ξ β : ℝ}

theorem selector_of_eventually {b : (i : ℕ) → List (S.Letter i)}
    (hd : Tendsto (fun i => S.wordDensity i (b i)) atTop (𝓝 x))
    (hθ : 0 < θ) (hp : 0 < β)
    (he : ∀ᶠ i in atTop, ∃ w : List (S.Letter i),
      Universal (S.A i) w ⌊β*S.n i/2⌋₊ ∧
      (w.length : ℝ) ≤ (S.n i : ℝ)^(3-θ) ∧
      ((S.A i).rank w : ℝ) ≤ (S.A i).rank (b i) ∧
      ((S.A i).rank (b i) : ℝ) - (S.A i).rank w ≤
        11*(S.n i/(S.n i:ℝ)^θ)) :
    Nonempty (Selector S x) := by
  classical
  have sel {P : (i : ℕ) → List (S.Letter i) → Prop}
      (h : ∀ᶠ i in atTop, ∃ w, P i w) :
      ∃ w : (i : ℕ) → List (S.Letter i), ∀ᶠ i in atTop, P i (w i) := by
    refine ⟨fun i => if h : ∃ w, P i w then h.choose else [],?_⟩
    filter_upwards [h] with i hi
    rw [dite_eq_left hi]
    exact hi.choose_spec
  obtain ⟨w,hw⟩ := sel he
  refine ⟨⟨θ,hθ,w,?_,hw.mono (fun i hi => hi.2.1),?_⟩⟩
  · have hsmall : Tendsto (fun i => 11/(S.n i:ℝ)^θ) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hθ).comp S.size_tendsto)
    have hb := hd.sub hsmall
    rw [sub_zero] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hb hd
    · filter_upwards [hw] with i hi
      have hn := S.real_size_pos i
      dsimp [Sequence.wordDensity]
      rw [sub_le_comm, ← sub_div, div_le_iff₀ hn]
      exact hi.2.2.2.trans_eq (by ring)
    filter_upwards [hw] with i hi
    exact div_le_div_of_nonneg_right hi.2.2.1 (S.real_size_pos i).le
  intro K
  filter_upwards [hw,S.size_tendsto.eventually (eventually_ge_atTop (2*K/β))]
    with i hi hk
  apply hi.1.mono
  apply Nat.le_floor
  change 2*(K:ℝ)/β ≤ S.n i at hk
  rw [div_le_iff₀ hp] at hk
  linarith only [hk]

theorem eventually_selectorScale {α : ℝ} (hα : 0 < α)
    (hθ : 0 < θ) (hs : θ ≤ 1/100) (hξ : 8*θ ≤ ξ) :
    ∀ᶠ n : ℕ in atTop, SelectorScale n α θ ξ := by
  have hr : Tendsto (fun n : ℕ => (n:ℝ)^θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hr.eventually (eventually_ge_atTop 1000),
    hr.eventually (eventually_ge_atTop (1000/α)),
    Scale.eventually_route_short (by norm_num : (0:ℝ) < 1/4)] with n hn hb hd hm
  exact ⟨hn,hb,(div_le_iff₀ hα).mp hd,hs,hξ,hθ,hm⟩

end Cerny.Rowan
