module

public import Cerny.RecordsFourCuts

/-!
# Simultaneous cuts and the fresh return law

We append one fixed mixer word to all previous suffixes. The
new cut supplies an independent mixer with empty suffix.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

theorem cuts (g : Route A X G B d ρ) (ha : 1 ≤ a) (hδ : 0 ≤ δ)
    (hp : a * (ρ + (2*d + ((rare A X G δ).card:ℝ)) / X.card) ≤ 1) (t : ℕ) :
    ∃ w s v, Cuts A X G B d t a δ w s v ∧
      ∀ b, (∀ i, ∃ q, G.word i = q ++ b) → ∀ j, v j = [] ∨ ∃ q, v j = q ++ b := by
  induction t with
  | zero =>
    refine ⟨[], fun _ => 0, fun _ => [], ⟨short_nil, fun _ => short_nil, ?_, ?_⟩, ?_⟩ <;> simp
  | succ t ih =>
    obtain ⟨w,s,v,h,_⟩ := ih
    let V := rare A X G δ
    obtain ⟨i,hi⟩ := choose_next g V ha hp w s
    let v' : Fin (t+1) → List ι := Fin.snoc (fun j => v j ++ G.word i) []
    let w' := w ++ G.word i
    have hw := Short.next g h.whole i
    refine ⟨w', stepCost A V w' s, v', ⟨hw, ?_, ?_, ?_⟩, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun z => ?_) j
      · simpa [v'] using (short_nil (A:=A) (X:=X) (B:=B) (d:=d) (t:=t+1))
      · simpa [v'] using Short.next g (h.suff z) i
    · rw [pow_succ', mul_assoc]
      exact hi.trans (mul_le_mul_of_nonneg_left h.cost (by norm_num))
    · intro x hx
      let y := A.evalFrom x w'
      have hy : y ∈ X := hw.2.1 (A.mem_act.mpr ⟨x,hx,rfl⟩)
      have hold : (t : ℝ)*(1-δ) ≤ s x + ∑ j, G.law.prob
          (fun r => y ∈ A.act X (G.word r ++ (v j ++ G.word i))) := by
        apply (h.hits x hx).trans
        apply add_le_add_right
        refine sum_le_sum fun j _ => G.law.prob_mono fun r hmem => ?_
        rw [← List.append_assoc, DFA.act_append]
        exact A.mem_act.mpr ⟨_,hmem,(A.evalFrom_of_append x w (G.word i)).symm⟩
      rw [Fin.sum_univ_castSucc]
      simp only [v', Fin.snoc_castSucc, Fin.snoc_last, List.append_nil, Nat.cast_succ,
        stepCost, Nat.cast_add]
      change (t + (1:ℝ)) * (1 - δ) ≤ (s x : ℝ) + ((if y ∈ V then 1 else 0 : ℕ) : ℝ) +
        ((∑ j, G.law.prob (fun r => y ∈ A.act X (G.word r ++ (v j ++ G.word i)))) +
        G.law.prob (fun r => y ∈ A.act X (G.word r)))
      by_cases hv : y ∈ V
      · rw [ite_eq_left hv, Nat.cast_one]
        have hn := G.law.prob_nonneg (fun r => y ∈ A.act X (G.word r))
        linarith only [hold, hn, hδ]
      · rw [ite_eq_right hv, Nat.cast_zero]
        have hh : 1 - δ ≤ G.law.prob (fun r => y ∈ A.act X (G.word r)) :=
          le_of_not_gt fun hlt => hv (mem_filter.mpr ⟨hy,hlt⟩)
        linarith only [hold, hh]
    · intro b hb j
      refine Fin.lastCases ?_ (fun z => ?_) j
      · left; simp [v']
      · right
        obtain ⟨p,hp⟩ := hb i
        exact ⟨v z ++ p,by simp [v', hp]⟩

def suffixes (ht : 0 < t) (v : Fin t → List ι) : Draw ι where
  Ω := Fin t
  finite := inferInstance
  law := FiniteLaw.uniformOn univ ⟨⟨0,ht⟩, mem_univ _⟩
  word := v

theorem Cuts.hit {w : List ι} {s : Fin n → ℕ} {v : Fin t → List ι}
    (h : Cuts A X G B d t a δ w s v) (ha : 1 ≤ a) (ht : 0 < t)
    (hk : 2 ^ t * (n:ℝ) < a ^ k) (ht' : (k:ℝ) ≤ t*δ)
    (x : Fin n) (hx : x ∈ X) :
    1 - 2*δ ≤ (G.append (suffixes ht v)).law.prob
      fun j => A.evalFrom x w ∈ A.act X ((G.append (suffixes ht v)).word j) := by
  have hs : s x < k := by
    apply lt_of_not_ge
    intro e
    have hl : a^k ≤ a^(s x) := pow_le_pow_right₀ ha e
    have h0 := zero_le_one.trans ha
    exact (not_le.mpr hk) (hl.trans ((single_le_sum (s := univ) (f := fun i => a^s i)
      (fun _ _ => by positivity) (mem_univ x)).trans h.cost))
  have hr : (s x:ℝ) ≤ t*δ := (Nat.cast_le.mpr hs.le).trans ht'
  let d := FiniteLaw.uniformOn (univ : Finset (Fin t)) ⟨⟨0,ht⟩, mem_univ _⟩
  change 1-2*δ ≤ (G.law.prod d).mean fun j =>
    flag (A.evalFrom x w ∈ A.act X (G.word j.1 ++ v j.2))
  rw [G.law.mean_prod, G.law.mean_comm]
  unfold d
  erw [FiniteLaw.mean_uniformOn, card_univ, Fintype.card_fin,
    ← div_eq_inv_mul, le_div_iff₀ (Nat.cast_pos.mpr ht)]
  have hh := h.hits x hx
  unfold FiniteLaw.prob at hh
  linarith only [hh, hr]

end Cerny.Four

