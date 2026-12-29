module

public import Cerny.ModelExclusive
public import Cerny.ModelOrbit
public import Cerny.RecordsModelTraining

/-!
# Common linear model (57)–(59). Fixed coefficients after training

An assignment of one group to each physical state is made before the
fresh draw. Its errors lie in a common subspace of small mean dimension.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

open Four Module Finset
open scoped Classical

variable {n J r : ℕ} {ι Ω : Type*} [Fintype Ω] {A : DFA ι (Fin n)}
    {I : Finset (Fin n)} {W : Submodule ℚ (Fin n → ℚ)}
    {α : Fin n → Coef I} {η δ : ℝ} {p : FiniteLaw Ω} {w : Ω → List ι}

theorem rank_sup {V κ : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (s : Finset κ) (F : κ → Submodule ℚ V) :
    finrank ℚ ↥(s.sup F) ≤ ∑ k ∈ s, finrank ℚ (F k) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [sum_insert hk,Finset.sup_insert]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (F k) (s.sup F)
    omega

/-- Pointwise interpolation on independent tests. -/
def Interpolated (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ)) (I : Finset (Fin n))
    (p : FiniteLaw Ω) (w : Ω → List ι) (J : ℕ) (δ : ℝ) : Prop :=
  ∀ x : Fin n, (p.powers (J+1)).prob (fun z => ¬ Fits A W I (w ∘ z) x) ≤ δ

def Err (A : DFA ι (Fin n)) (W : Submodule ℚ (Fin n → ℚ)) (α : Fin n → Coef I)
    (w : List ι) (x : Fin n) : Feature W :=
  coord W (A.evalFrom x w) - read A W I w (α x)

theorem fix_coeff {x : Fin n} {v : Fin J → Ω}
    (hη : η < 1)
    (h : p.prob (fun i => ¬ Fits A W I (w ∘ (Fin.cons i v : Fin (J+1) → Ω)) x) ≤ η) :
    ∃ c : Coef I, (∀ hx : x ∈ I, c = Pi.single ⟨x,hx⟩ 1) ∧
      ∀ k, read A W I (w (v k)) c = coord W (A.evalFrom x (w (v k))) := by
  by_cases hx : x ∈ I
  · exact ⟨Pi.single ⟨x,hx⟩ 1,fun _ => rfl,fun k => read_single A W _ ⟨x,hx⟩⟩
  have he : ∃ i, Fits A W I (w ∘ (Fin.cons i v : Fin (J+1) → Ω)) x := by
    by_contra! hh
    simp only [hh,not_false_eq_true,FiniteLaw.prob,flag_of_true,FiniteLaw.mean_const] at h
    exact not_le_of_gt hη h
  obtain ⟨i,c,hc⟩ := he
  exact ⟨c,fun he => (hx he).elim, fun k => by simpa using hc k.succ⟩

theorem Interpolated.assign (h : Interpolated A W I p w J δ)
    (hδ : 0 ≤ δ) (hη : 0 < η) (hη' : η < 1) (hfit : (3*δ/η)^r*n < 1) :
    ∃ α : Fin n → Coef I, Assigned α ∧ ∃ D : Ω → Submodule ℚ (Feature W),
      p.mean (fun i => (finrank ℚ (D i) : ℝ)) ≤ 2*r*I.card/(J+1:ℝ) ∧
      ∀ x, p.prob (fun i => Err A W α (w i) x ∉ D i) ≤ η := by
  let F := fun i => read A W I (w i)
  let bad (x : Fin n) (v : Fin J → Ω) := p.prob fun i =>
    ¬ Fits A W I (w ∘ (Fin.cons i v : Fin (J+1) → Ω)) x
  let cost (v : Fin J → Ω) := p.mean fun i => (finrank ℚ (errorSpace F v i) : ℝ)
  have he (x : Fin n) : (p.powers J).mean (bad x) ≤ δ := by
    have ht := h x
    rw [FiniteLaw.prob,p.mean_cons,p.mean_comm] at ht
    exact ht
  have hcost : (p.powers J).mean cost ≤ (I.card:ℝ)/(J+1:ℝ) := by
    simpa only [Coef,finrank_pi,Fintype.card_coe] using errorSpace_cost p F J
  obtain ⟨g,s,hg,hs⟩ := training (p.powers J) bad cost
    (fun _ => p.mean_nonneg fun _ => Nat.cast_nonneg _) (fun _ _ => p.prob_nonneg _)
    hδ hη hcost he r (by simpa using hfit)
  choose α hα hread using fun x => fix_coeff hη' (hs x)
  let T (k : Fin r) (i : Ω) := errorSpace F (g k) i
  let D (i : Ω) := univ.sup fun k => T k i
  refine ⟨α,fun x => hα x.val x.property,D,?_,?_⟩
  · let c (k : Fin r) (i : Ω) := (finrank ℚ (T k i) : ℝ)
    have hu (i) : (finrank ℚ (D i) : ℝ) ≤ ∑ k, c k i := by
      dsimp only [c,D]
      exact_mod_cast rank_sup univ (fun k => T k i)
    apply (p.mean_mono hu).trans
    rw [p.mean_sum univ c]
    apply (sum_le_sum (s:=univ) fun k _ => hg k).trans_eq
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
    ring
  intro x
  apply le_trans _ (hs x)
  apply p.prob_mono
  rintro i hi ⟨b,hb⟩
  apply hi
  apply (Finset.le_sup (f:=fun k => T k i) (mem_univ (s x)))
  have hx (k) : F (g (s x) k) b = F (g (s x) k) (α x) := by
    rw [show F _ (α x) = _ from hread x k]
    simpa [F] using hb k.succ
  have hz : F i b = coord W (A.evalFrom x (w i)) := by simpa [F] using hb 0
  rw [Err,← hz]
  exact errorSpace_mem F hx i

end Cerny.Model
