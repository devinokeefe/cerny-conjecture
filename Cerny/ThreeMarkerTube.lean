module

public import Cerny.ThreeMarkerPair
public import Cerny.ThreeMarkerPull

/-!
# Selector pulses (7)–(8). A fixed attempted double

The terminal triple and the two prescribed antecedents are held fixed
while the preceding mixer is sampled. The cost of landing in a large
evaluation class is paid in this order. The opposite order is used
later for the remaining, small classes.
-/

@[expose] public section
noncomputable section

namespace Cerny.Triple.Incidence

open Finset Stat Diffuse _root_.Cerny.Triple.Tree
open scoped Classical

variable {n K B H R : ℕ} {ι : Type*} {Ω : Type} [Fintype Ω]
    {A : DFA ι (Fin n)} {Y Z T B₀ : Finset (Fin n)}
    {G : Draw ι} {ρ ρ' : Fin n → ℝ} {e d M E : ℝ} {D h u : List ι}
    {x : Fin n} {p : FiniteLaw Ω} {C : Ω → Finset (Finset (Fin n))}

def narrow (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι)
    (R : ℕ) (w : List ι) (C : Finset (Finset (Fin n))) (x : Fin n) :=
  ∃ y ∈ list A Y D R w x, common C x (A.evalFrom y w)

variable (a : Data A Y G ρ ρ' Z B₀ h B K e d)
include a

theorem miss_single (hd : doubleAt A Y B₀ u x) :
    G.law.prob (fun j => ∃ y ∈ cell A Y u x, (cell A Y (G.word j) y).card ≠ 1) ≤ 2*e := by
  apply le_trans (G.law.prob_exists_le_sum (cell A Y u x)
    (fun y j => (cell A Y (G.word j) y).card ≠ 1))
  apply le_trans (b := ∑ _y ∈ cell A Y u x, e)
  · exact sum_le_sum fun y hy => a.single y (mem_filter.mp hy).1
      (fun h => disjoint_left.mp hd.2 hy h)
  rw [sum_const,nsmul_eq_mul,hd.1,Nat.cast_ofNat]

theorem hit_wide (hf : fits ρ (A.hits Y u T)) (D : List ι) (R : ℕ) :
    G.law.prob (fun j => ∃ y ∈ Kernel.wide A Y D R,
      A.evalFrom y (G.word j) ∈ A.hits Y u T) ≤
      (Kernel.wide A Y D R).card * (d/n) := by
  apply le_trans (G.law.prob_exists_le_sum (Kernel.wide A Y D R)
    (fun y j => A.evalFrom y (G.word j) ∈ A.hits Y u T))
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum fun y hy => a.hit _ (filter_subset _ _) hf.le_two y
    (Kernel.mem_wide.mp hy).1

variable (t : Terminal A Y D ρ ρ' p C H M E e)
include t

theorem tube (hu : A.act Y u ⊆ Y) (i : Ω) (ht : T ∈ C i)
    (hx : x ∈ T) (hd : doubleAt A Y B₀ u x) (j : G.Ω)
    (hj : fits ρ (A.hits Y (G.word j++u) T))
    (hr : regular A Y B₀ (G.word j++u) T)
    (hp : ∀ y ∈ cell A Y u x, (cell A Y (G.word j) y).card = 1)
    (R : ℕ) :
    (∃ y ∈ Kernel.wide A Y D R, A.evalFrom y (G.word j) ∈ A.hits Y u T) ∨
    narrow A Y D R (G.word j ++ u) (C i) x := by
  obtain ⟨w,z,hw⟩ := t.actual i T ht
  have h₂ := two_after (a.returns j) hd.1 hp
  have h₃ := three a (show A.hits Y (G.word j++u) T ⊆ Y from filter_subset _ _) hj hr
  have hs : A.act Y (G.word j++u) ⊆ Y := by
    rw [A.act_append]
    exact (A.act_mono (a.returns j) u).trans hu
  obtain ⟨y,hy,hn,hm,ha⟩ := prescribed hs hx hw h₂ h₃
  by_cases hb : y ∈ Kernel.wide A Y D R
  · exact Or.inl ⟨y,hb,A.mem_hits.mpr ⟨a.returns _ (A.mem_act.mpr ⟨y,hy,rfl⟩),
      by simpa only [DFA.evalFrom_of_append] using hm⟩⟩
  exact Or.inr ⟨y,mem_filter.mpr ⟨hy,hb,ha⟩,Ne.symm hn,T,ht,hx,hm⟩

end Cerny.Triple.Incidence
