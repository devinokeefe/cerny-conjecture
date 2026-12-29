module

public import Cerny.RecordsModelFlags

/-! # Routing a single point in the observed pair -/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Stat Four Rowan Finset Module

universe u

variable {n d B H K : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {Y X Z T : Finset (Fin n)}
    {a v w h D : List ι} {L R : Draw ι} {ε δ E c π : ℝ}
    {W U : Submodule ℚ (Fin n → ℚ)}

open Chart

variable {C α : ℝ}

theorem Frame.routed (f : Frame A Y a W L R H d C α ε)
    (x y : Fin n) (hh : h.length ≤ n) :
    L.law.mean (fun i => R.law.prob (fun j =>
      seen A Y (L.word i) x (run A Y a L R h i j))) ≤
    3*ε + L.law.mean (fun i => R.law.prob (fun j =>
      multi Y (run A Y a L R [] i j) (A.evalFrom y (R.word j ++ a)))) := by
  obtain ⟨v,hv,hl⟩ := f.connected.short_route (A.evalFrom x h) y
  rw [Fintype.card_fin] at hl
  have hs : (h++v).length ≤ 2*n := by rw [List.length_append]; omega
  apply (f.insert.left_event (h:=h) (by omega) hs
    (fun i r => seen A Y (L.word i) x r)).trans
  rw [show 3*ε = 2*ε + ε by ring,add_assoc]
  apply add_le_add le_rfl
  apply le_trans _ (f.insert.right_event hs
    (fun j r => multi Y r (A.evalFrom y (R.word j ++ a))))
  apply L.law.mean_mono
  intro i
  apply R.law.prob_mono
  rintro j ⟨k,hk,hz⟩
  have he : run A Y a L R (h++v) i j k = A.evalFrom y (R.word j ++ a) := by
    simp only [run,obs,DFA.evalFrom_of_append,hk,hv]
  rwa [he] at hz

theorem Frame.seen_bound (f : Frame A Y a W L R H d C α ε)
    (x : Fin n) (hh : h.length ≤ n) :
    L.law.mean (fun i => R.law.prob (fun j =>
      seen A Y (L.word i) x (run A Y a L R h i j))) ≤
    3*ε + 3*d/(Y.card:ℝ) := by
  have hm : 0 < (Y.card:ℝ) :=
    lt_of_lt_of_le (mul_pos f.positive (by exact_mod_cast (show 0 < n by simpa using A.card_pos))) f.dense
  have hb : ∑ y ∈ Y, L.law.mean (fun i => R.law.prob (fun j =>
      multi Y (run A Y a L R [] i j) (A.evalFrom y (R.word j ++ a)))) ≤ 3*d := by
    unfold FiniteLaw.prob
    rw [← L.law.mean_sum]
    apply L.law.mean_le
    intro i
    rw [← R.law.mean_sum]
    apply R.law.mean_le
    intro j
    have hr := f.room i j
    simp only [run,List.nil_append]
    exact flags A Y (f.loss _ (by simp only [List.length_append]; omega))
      (f.loss _ (by rw [List.length_append]; omega))
  have hv := sum_le_sum (s:=Y) (fun y _ => f.routed x y hh)
  rw [sum_const,sum_add_distrib,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hv
  apply le_of_mul_le_mul_left _ hm
  rw [mul_add,mul_div_cancel₀ _ hm.ne']
  exact hv.trans (add_le_add le_rfl hb)

end Cerny.Model

