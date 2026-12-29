module

public import Cerny.RecordsStopInsertion

/-!
# Subquadratic mixing. From restricted insertion to full-state mixing
-/

@[expose] public section
noncomputable section

namespace Cerny.Short

open Stat

universe u

variable {n C L k N H : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y R : Finset (Fin n)} {U P W : Draw ι} {b : List ι}

variable {Ω : Type*} [Fintype Ω] {ε δ : ℝ} {T : ℕ}

theorem terminal_law (A : DFA ι (Fin n)) (P : Draw ι) (d : FiniteLaw Ω)
    (G : Ω → List ι) (x : Fin n) :
    outputLaw A (P.law.prod d) (fun i => G i.2 ++ P.word i.1) x =
      P.law.mixture (fun i => outputLaw A d (fun j => G j ++ P.word i) x) := by
  apply FiniteLaw.eq_of_wt_eq
  funext y
  simp only [outputLaw,FiniteLaw.wt_transport,FiniteLaw.wt_mixture,FiniteLaw.mean_prod]

theorem projection (P : Draw ι) (d : FiniteLaw Ω) (G : Ω → List ι)
    {x : Fin n} {h : List ι} (hx : x ∈ A.act Y h) (u : List ι) :
    let X := outputLaw A (P.law.prod d) (fun i => G i.2 ++ P.word i.1)
    (X x).lone (X (A.evalFrom x u)) ≤ distance A Y P d G h u := by
  obtain ⟨y,hy,rfl⟩ := A.mem_act.mp hx
  dsimp only
  rw [terminal_law,terminal_law]
  apply (P.law.lone_mixture_shared _ _).trans
  apply P.law.mean_mono
  intro i
  have he := (arrayLaw A Y d G h (P.word i)).lone_transport
    (arrayLaw A Y d G (h ++ u) (P.word i)) (fun f => f ⟨y,hy⟩)
  simpa only [outputLaw,arrayLaw,FiniteLaw.transport_transport,
    DFA.evalFrom_of_append] using he

theorem Insertion.mixer (h : Insertion A (A.fullImage b) P T n ε) (hp : Through P H)
    (hc : A.StronglyConnected) (hδ : 0 < δ)
    (hd : ∀ v : List ι, v.length ≤ T → δ*n ≤ (A.rank (b ++ v):ℝ)) :
    HasMixer A (T+H) (2*ε/δ) := by
  obtain ⟨Ξ,hΞ,p,V,Ω,hΩ,d,G,hlen,hins⟩ := h
  obtain ⟨i⟩ := p.exists_sample
  obtain ⟨j⟩ := d.exists_sample
  let W := fun t : P.Ω × Ω => G t.2 ++ P.word t.1
  let X := outputLaw A (P.law.prod d) W
  refine ⟨_,inferInstance,P.law.prod d,W,?_,?_⟩
  · intro t
    unfold W
    rw [List.length_append]
    exact Nat.add_le_add (by have := hlen i t.2; omega) (hp t.1)
  have hv (a : Ξ) : δ * Fintype.card (Fin n) ≤ (A.rank (b ++ V a):ℝ) := by
    rw [Fintype.card_fin]
    exact hd _ (by have := hlen a j; omega)
  obtain ⟨x,hx⟩ := exists_frequent_state p (fun i => b ++ V i) hv
  simp only [DFA.fullImage_append] at hx
  have hrow (y : Fin n) : (X x).lone (X y) ≤ ε / δ := by
    obtain ⟨u,hu,hl⟩ := hc.short_route x y
    rw [Fintype.card_fin] at hl
    let r := (X x).lone (X y)
    have hr : 0 ≤ r := FiniteLaw.lone_nonneg _ _
    have htest (a : Ξ) : flag (x ∈ A.act (A.fullImage b) (V a)) * r ≤
        distance A (A.fullImage b) P d G (V a) u := by
      by_cases ha : x ∈ A.act (A.fullImage b) (V a)
      · rw [flag_of_true ha,one_mul]
        simpa only [r,X,W,hu] using projection P d G ha u
      rw [flag_of_false ha,zero_mul]
      exact P.law.mean_nonneg (fun _ => FiniteLaw.lone_nonneg _ _)
    have hmean := (p.mean_mono htest).trans (hins u (by omega))
    rw [FiniteLaw.mean_mul] at hmean
    exact (le_div_iff₀' hδ).mpr ((mul_le_mul_of_nonneg_right hx hr).trans hmean)
  intro y z
  apply (FiniteLaw.lone_triangle _ (X x) _).trans
  rw [FiniteLaw.lone_comm (X y),two_mul,add_div]
  exact add_le_add (hrow y) (hrow z)

end Cerny.Short
