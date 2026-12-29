module

public import Cerny.MarkerCount
public import Cerny.MarkerJoint
public import Cerny.MarkerRadius
public import Cerny.MarkerTranslate

/-!
# G. Growth of the classes of a marker

One dependent random choice retains a set with all joint frequencies
large. The short translates of this set fill a ball about every point.
Averaging over the return law bounds the number of small cells.
-/

@[expose] public section
noncomputable section

namespace Cerny.Marker

open Stat Finset Filter

universe u v

theorem growth {s a g δ β ξ : ℝ} (hs : 0 < s) (ha : 0 < a) (hg : g < 1)
    (hsg : g < s+a) (hδ : 0 < δ) (hβ : 0 < β) (hξ : 0 < ξ) :
    Growth.{u,v} s a g δ β ξ := by
  obtain ⟨τ,ht,k,hk⟩ := eventual_margins hs ha hg hsg hδ hβ hξ
  refine ⟨τ,ht,?_⟩
  filter_upwards [hk] with n m
  intro ι σ A Y L R b P U hc hY hloss hi hmetric hu hf hd
  have hp := m.npos
  have hr := m.retained hδ.le hu
  obtain ⟨V,hvu,hv,hq⟩ := joint hδ.le (by positivity : 0 ≤ (n:ℝ)^(-τ))
    hf k ((zero_lt_one.trans m.big).trans_le hr)
  have hv' := hr.trans hv
  have hvn : 1 < V.card := by exact_mod_cast m.big.trans_le hv'
  have hd' := fun i (hi : i ∈ V) j (hj : j ∈ V) => hd i (hvu hi) j (hvu hj)
  obtain ⟨hprot, hdist⟩ := translates m.room (by linarith only [ht,m.error] : τ ≤ a)
    ht.le hq hd' hi hmetric
  have hball (x : Fin n) :
      (n:ℝ)^(g+2*τ) ≤ ((level (dist A P R b x) ((n:ℝ)^(-2*τ))).card : ℝ) := by
    by_cases hlarge : β*n ≤ ((level (dist A P R b x) ((n:ℝ)^(-2*τ))).card : ℝ)
    · exact (m.linear_bound hβ).trans hlarge
    have hgrowth := level_growth hc hvn hprot (dist_same A P R b x)
      (fun w hw i hi j hj => (dist_triangle A P R b x (A.evalFrom i w) (A.evalFrom j w)).trans
        (add_le_add le_rfl (hdist w hw i hi j hj))) (by positivity) (lt_of_not_ge hlarge)
      m.radius
    exact (m.ball_size hv').trans (Nat.cast_le.mpr hgrowth)
  exact m.finish (small_count hY hloss hball (by positivity))

end Cerny.Marker
