module

public import Cerny.RecordsFourPaths
public import Cerny.RecordsFourInput
public import Cerny.ChartCap

/-!
# Pointwise coverage on a trimmed image

The same word trims X and closes any original return law onto
the new image. The randomized suffix law is independent of the
starting point and has the original one-point diameter.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H L e : ℕ} {R : Finset (Fin n)} {w : List ι} {U : Draw ι}

def close (G : Draw ι) (w : List ι) : Draw ι :=
  ⟨G.Ω, G.finite, G.law, fun i => G.word i ++ w⟩

theorem Short.route (g : Route A X G B d ρ) (h : Short A X L e w) :
    Route A (A.act X w) (close G w) (B+L) (d+e) ρ := by
  refine ⟨g.nonempty.image _, ?_, ?_, ?_, g.mix.suffix w⟩
  · intro i
    change A.act (A.act X w) (G.word i ++ w) ⊆ _
    rw [DFA.act_append]
    exact A.act_mono ((A.act_mono h.2.1 _).trans (g.returns i)) _
  · intro i
    change (G.word i ++ w).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (g.room i) h.1
  · intro i
    change _ - (A.act (A.act X w) (G.word i ++ w)).card ≤ _
    rw [DFA.act_append]
    have h₁ := (A.loss_subset h.2.1 (G.word i)).trans (g.loss i)
    have h₂ := (A.loss_subset ((A.act_mono h.2.1 _).trans (g.returns i)) w).trans h.2.2
    omega

structure Refresh (A : DFA ι (Fin n)) (X : Finset (Fin n))
    (U : Draw ι) (w : List ι) (H : ℕ) (ρ : ℝ) : Prop where
  returns : U.Returns A X
  room : ∀ i, (U.word i).length ≤ H
  hit : ∀ y ∈ A.act X w, 999 / 1000 ≤ U.law.prob (fun j => y ∈ A.act X (U.word j))
  mix : Mixer A U.law U.word ρ

theorem refresh (g : Route A X G B d ρ) (ha : 1 ≤ a)
    (hp : a * (ρ + (2002*d : ℝ) / X.card) ≤ 1) (ht : 0 < t)
    (hk : 2^t * (n:ℝ) < a^k) (ht' : 2000*k ≤ t) :
    ∃ w U, Short A X (t*B) (t*d) w ∧ Refresh A X U w (B + t*B) ρ ∧
      (∀ b, (∀ i, ∃ q, G.word i = q ++ b) → ∀ j, ∃ q, U.word j = q ++ b) ∧
      ∀ Z, (∀ i, A.act Z (G.word i) ⊆ X) → ∀ i, A.act Z (U.word i) ⊆ X := by
  let δ : ℝ := 1 / 2000
  have hr := rare_card g δ
  have hs : (2*d:ℝ) + (rare A X G δ).card ≤ 2002*d := by
    unfold δ at *
    linarith only [hr]
  obtain ⟨w,s,v,h,htail⟩ := cuts g ha (by unfold δ; norm_num : 0 ≤ δ)
    ((mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right
      hs (Nat.cast_nonneg _))) (zero_le_one.trans ha)).trans hp) t
  refine ⟨w, G.append (suffixes ht v), h.whole, ⟨?_, ?_, ?_,
    g.mix.append (suffixes ht v).law (suffixes ht v).word⟩, ?_, ?_⟩
  · exact g.returns.append (fun j => (h.suff j).2.1)
  · rintro ⟨i,j⟩
    change (G.word i ++ v j).length ≤ _
    rw [List.length_append]
    exact Nat.add_le_add (g.room i) (h.suff j).1
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hy
    have ht'' : (2000:ℝ)*k ≤ t := by exact_mod_cast ht'
    apply le_trans _ (h.hit ha ht hk (by unfold δ; linarith only [ht'']) x hx)
    unfold δ
    norm_num
  · rintro b hb ⟨i,j⟩
    change ∃ q, G.word i ++ v j = q ++ b
    rcases htail b hb j with hj | ⟨p,hp⟩
    · simpa [hj] using hb i
    · exact ⟨G.word i ++ p, by simp only [hp, List.append_assoc]⟩
  · rintro Z hZ ⟨i,j⟩
    change A.act Z (G.word i ++ v j) ⊆ X
    rw [DFA.act_append]
    exact (A.act_mono (hZ i) _).trans (h.suff j).2.1

theorem atom (hr : R.Nonempty) (hp : A.Protected R H)
    (hU : ∀ i, (U.word i).length ≤ H) (hm : Mixer A U.law U.word ρ) (x y : Fin n) :
    U.law.prob (fun j => A.evalFrom x (U.word j) = y) ≤ ρ + 1/R.card := by
  let q := FiniteLaw.uniformOn R hr
  have hrow : meanCounts A R U.law U.word y ≤ 1 := by
    unfold meanCounts
    apply U.law.mean_le
    intro i
    rw [counts, push_setRow_of_inj (hp _ (hU i)), setRow]
    split <;> simp
  have hmass : (A.wordLaw U.law U.word q).wt y ≤ 1 / R.card := by
    rw [meanCounts_eq A hr] at hrow
    exact (le_div_iff₀' (Nat.cast_pos.mpr (card_pos.mpr hr))).mpr hrow
  have hc := ((outputLaw A U.law U.word x).abs_wt_sub_le_lone (A.wordLaw U.law U.word q) y).trans
    (hm.input x q)
  have he : U.law.prob (fun j => A.evalFrom x (U.word j) = y) =
      (outputLaw A U.law U.word x).wt y := by
    rw [outputLaw, FiniteLaw.wt_transport]
    rfl
  rw [he]
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hc)).trans (add_le_add le_rfl hmass)

theorem Refresh.cover (h : Refresh A X U w H ρ) (hr : R.Nonempty)
    (hp : A.Protected R L) (hh : H ≤ L) :
    Cover A X (A.act X w) U L (ρ + 1/R.card) :=
  ⟨h.returns,fun i => (h.room i).trans hh,h.hit,atom hr (hp.mono hh) h.room h.mix⟩

end Cerny.Four

