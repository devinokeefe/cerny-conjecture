module

public import Cerny.RecordsFourTraffic
public import Cerny.RecordsFourJoint
public import Cerny.RecordsFourEnd

/-!
# The probabilistic terminal cap at ratio four

The terminal is optimized before the prefix is chosen. Expectation
of the convex remainder is small for every fixed prefix, including
an independent random lift of that prefix.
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

theorem Ends.arrive (h : Ends A (b⁻¹ • row A X G) u D T R M)
    (hX : X.Nonempty) (hm : Mixer A G.law G.word ρ)
    (hr : 0 < (R.card:ℝ)) (he : b⁻¹ * X.card = (R.card:ℝ))
    (hρ : ρ ≤ 1/50) (x : Fin n) :
    95/100 ≤ G.law.prob (fun i => A.evalFrom x (G.word i ++ (u ++ D)) ∈ A.act T D) := by
  have hl := h.mass.trans (traffic hX hm hr he _ _ x)
  have hx := (mul_le_mul_iff_right₀ hr).mp
    ((mul_comm (97/100:ℝ) (R.card:ℝ)).symm.trans_le hl)
  have he' : G.law.prob (fun i => A.evalFrom x (G.word i ++ u) ∈ T) ≤
      G.law.prob (fun i => A.evalFrom x (G.word i ++ (u ++ D)) ∈ A.act T D) := by
    apply G.law.prob_mono
    intro i hi
    rw [← List.append_assoc, DFA.evalFrom_of_append]
    exact A.mem_act.mpr ⟨_,hi,rfl⟩
  linarith only [he',hx,hρ]

theorem Ends.cap (h : Ends A (b⁻¹ • row A X G) u D T R M)
    (z : Minimizes A (radius 4) p₀ (b⁻¹ • row A X G) u)
    (hX : X.Nonempty) (hg : Refresh A X G w H ρ)
    (hb : 0 < b) (hb' : b ≤ 41/10) (hp : 0 ≤ p₀)
    (he : b⁻¹ * X.card = (R.card:ℝ))
    (hfee : 20*(p₀*H) + R.card*ρ ≤ 1/32000) (v : List ι) (hv : v.length ≤ 4*H) :
    G.law.prob (fun i => ¬ Capped A (A.act X w)
      (v ++ (G.word i ++ (u ++ D))) (A.act T D)) ≤ 1/1000 := by
  let P := fun i => ¬ Capped A (A.act X w) (v ++ (G.word i ++ (u ++ D))) (A.act T D)
  have hf (i : G.Ω) : radius 4 * flag (P i) ≤ ∑ x ∈ T, Rowan.deviation (radius 4)
      (A.pushRow (v ++ G.word i ++ u) (b⁻¹ • row A X G) x) := by
    apply le_trans _ (far_cost A T (row A X G) b (by decide : 1 ≤ 4) _)
    refine mul_le_mul_of_nonneg_left ?_ (radius_pos (by decide)).le
    apply le_trans _ (hg.far hb hb' _ T)
    apply flag_mono
    exact fun hi hc => hi (by simpa only [List.append_assoc] using h.capped hc)
  have hr := (G.law.mean_mono hf).trans
    (z.retained hX hg.mix (inv_pos.mpr hb) hg.room hp h.deviation v)
  rw [G.law.mul_mean, he] at hr
  have hl : (v.length:ℝ) ≤ 4*H := by exact_mod_cast hv
  change G.law.mean (fun i => flag (P i)) ≤ _
  unfold radius at hr
  norm_num at hr
  linarith only [hr, hfee, mul_le_mul_of_nonneg_left hl hp]

theorem Ends.tests (h : Ends A (b⁻¹ • row A X G) u D T R M)
    (z : Minimizes A (radius 4) p₀ (b⁻¹ • row A X G) u)
    (hX : X.Nonempty) (hg : Refresh A X G w H ρ)
    (hb : 0 < b) (hb' : b ≤ 41/10) (hp : 0 ≤ p₀)
    (hr : 0 < (R.card:ℝ)) (he : b⁻¹ * X.card = (R.card:ℝ))
    (hρ : ρ ≤ 1/50) (hfee : 20*(p₀*H) + R.card*ρ ≤ 1/32000)
    (hU : ∀ j, (U.word j).length ≤ H) :
    Tests A (A.act X w) U G u D (A.act T D) H M :=
  tests_of_caps hg.room hU h.small_image (h.arrive hX hg.mix hr he hρ)
    (h.cap z hX hg hb hb' hp he hfee)

end Cerny.Four

