module

public import Cerny.RecordsStopLive
public import Cerny.RecordsStopRoute
public import Cerny.FanSparse

/-!
# Common selector. Sparse pair tests through a fixed return

A sparse law can be read after one more long suffix. Lift the target
relation through the bounded fibres only. For the remaining targets
compare the second endpoint to a uniform input on Y before the sparse
law. This comparison only uses the loss on Y, with no fibre bound on
the whole automaton.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {w : List ι} {L C D : ℕ} {ε : ℝ}

def largeTargets (A : DFA ι (Fin n)) (w : List ι) (C : ℕ) :=
  Finset.univ.filter fun y => C < (A.wordFibre w y).card

theorem largeTargets_bound (A : DFA ι (Fin n)) (w : List ι) (hC : 0 < C) :
    ((largeTargets A w C).card : ℝ) ≤ n / (C : ℝ) := by
  let H := largeTargets A w C
  rw [le_div_iff₀ (Nat.cast_pos.mpr hC), ← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans _ (wordFibre_total A w).le
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ H)
    (fun _ _ _ => Nat.cast_nonneg _))
  exact Finset.sum_le_sum (fun _ hx => Nat.cast_le.mpr ((Finset.mem_filter.mp hx).2.le))

def lifted (A : DFA ι (Fin n)) (w : List ι) (C : ℕ) (S : Fin n → Finset (Fin n))
    (x : Fin n) :=
  (S (A.evalFrom x w) \ largeTargets A w C).biUnion (A.wordFibre w)

theorem lifted_card (A : DFA ι (Fin n)) (w : List ι) (C : ℕ) {S : Fin n → Finset (Fin n)}
    (hs : ∀ x, (S x).card ≤ L) (x : Fin n) : (lifted A w C S x).card ≤ L * C := by
  apply le_trans (Finset.card_biUnion_le_card_mul _ _ C ?_)
  · exact Nat.mul_le_mul_right C ((Finset.card_le_card Finset.sdiff_subset).trans (hs _))
  intro y hy
  exact le_of_not_gt (fun h => (Finset.mem_sdiff.mp hy).2
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

theorem Route.final_visit (g : Route A Y G B d ρ) {x : Fin n} (hx : x ∈ Y)
    (hvisit : ∀ j, Y.card - (A.act Y (F.word j ++ w)).card ≤ D)
    (H : Finset (Fin n)) :
    (G.law.prod F.law).prob (fun i =>
      A.evalFrom x (G.word i.1 ++ F.word i.2 ++ w) ∈ H) ≤
      ρ + (2 * d + ((H.card : ℝ) + D)) / Y.card := by
  rw [FiniteLaw.prob, FiniteLaw.mean_prod, G.law.mean_comm]
  apply F.law.mean_le
  intro j
  let v := F.word j ++ w
  let J := A.hits Y v H
  have ht : J.card ≤ H.card + D := by
    have he := A.card_hits_add_card_act_le Y H v []
    rw [List.append_nil, DFA.act_nil] at he
    have hh : Y.card - (A.act Y v).card ≤ D := hvisit j
    unfold J
    omega
  have heq (i : G.Ω) :
      A.evalFrom x (G.word i ++ F.word j ++ w) ∈ H ↔ A.evalFrom x (G.word i) ∈ J := by
    have hi := g.returns i (A.mem_act.mpr ⟨x,hx,rfl⟩)
    simp only [J,v,DFA.mem_hits,hi,true_and,DFA.evalFrom_of_append]
  simp_rw [heq]
  apply (g.test x J).trans
  have ht' : (J.card : ℝ) ≤ H.card + (D : ℝ) := by exact_mod_cast ht
  gcongr

def thinOn (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (Q : Draw ι)
    (L : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ S : Fin n → Finset (Fin n), (∀ z, (S z).card ≤ L) →
    Q.law.prob (fun i => A.evalFrom x (Q.word i) ≠ A.evalFrom y (Q.word i) ∧
      A.evalFrom y (Q.word i) ∈ S (A.evalFrom x (Q.word i))) ≤ ε

def routePair (G F : Draw ι) (w : List ι) : Draw ι where
  Ω := G.Ω × F.Ω
  finite := inferInstance
  law := G.law.prod F.law
  word i := G.word i.1 ++ F.word i.2 ++ w

theorem Route.thin (g : Route A Y G B d ρ)
    (hvisit : ∀ j, Y.card - (A.act Y (F.word j ++ w)).card ≤ D)
    (hC : 0 < C) (hs : SparseLaw A F.law F.word (L * C) ε) :
    thinOn A Y (routePair G F w) L
      (ε + (ρ + (2 * d + (n / (C : ℝ) + D)) / Y.card)) := by
  intro x _ y hy S hS
  let Q := G.law.prod F.law
  let v := fun i : G.Ω × F.Ω => G.word i.1 ++ F.word i.2
  let X := fun i => A.evalFrom x (v i)
  let Z := fun i => A.evalFrom y (v i)
  let P := fun i => X i ≠ Z i ∧ Z i ∈ lifted A w C S (X i)
  let R := fun i => A.evalFrom (Z i) w ∈ largeTargets A w C
  have hP : Q.prob P ≤ ε :=
    hs.prepend G.law G.word x y _ (lifted_card A w C hS)
  have hR : Q.prob R ≤ ρ + (2 * d + (n / (C : ℝ) + D)) / Y.card := by
    have hh := g.final_visit hy hvisit (largeTargets A w C)
    have hh' : Q.prob R ≤ ρ +
        (2 * d + (((largeTargets A w C).card : ℝ) + D)) / Y.card := by
      simpa only [Q,R,Z,v,DFA.evalFrom_of_append] using hh
    have hsize := largeTargets_bound A w hC
    apply hh'.trans
    gcongr
  apply le_trans _ ((Q.prob_or_le P R).trans (add_le_add hP hR))
  apply Q.prob_mono
  intro i hi
  have hh : A.evalFrom (X i) w ≠ A.evalFrom (Z i) w ∧
      A.evalFrom (Z i) w ∈ S (A.evalFrom (X i) w) := by
    simpa only [routePair,X,Z,v,DFA.evalFrom_of_append] using hi
  by_cases hr : R i
  · exact Or.inr hr
  left
  exact ⟨fun he => hh.1 (congrArg (fun z => A.evalFrom z w) he),
    Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hh.2, hr⟩, A.mem_wordFibre.mpr rfl⟩⟩

end Cerny.Rowan
