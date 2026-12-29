module

public import Cerny.PhaseDiffuseEntropy

/-!
# G5. Transfer of an averaged adjacency relation to actual independent prefixes
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Stat Finset

variable {n D k L Q : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {u v : List ι} {π : Equiv.Perm (Fin n)}
    {G : Draw ι} {r ρ S : ℝ} {M : Fin n → Fin n → ℝ}

structure Stage (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (u : List ι) (Z : Finset (Fin n))
    (k : ℕ) (G : Draw ι) (r : ℝ) (L Q : ℕ) (M : Fin n → Fin n → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ M x y
  peak : ∀ x y, M x y ≤ r
  total : mass M ≤ (↑(k * (k-1) : ℕ) : ℝ) * Z.card
  realize : ∃ F : Draw ι, ∃ C : F.Ω × G.Ω → Finset (Fin n),
    Frame A Y u Z k F G C Q ∧ (∀ i, (F.word i).length ≤ L) ∧
    ∀ x y, matrix A Y u F G C x y ≤ M x y

namespace Stage

theorem initial (a : Input A Y u Z k S) (g : Rowan.Route A Y G L D ρ)
    (ht : Rowan.thinOn A Y G k r) (hr : 0 ≤ r) :
    ∃ M, Stage A Y u Z k G r 0 (2*D) M := by
  classical
  choose π hp using fun i => complete (g.returns i) (g.loss i)
  let F : Draw ι := Draw.pure []
  let C : F.Ω × G.Ω → Finset (Fin n) :=
    fun i => trim A Y (G.word i.2) (π i.2) u Z
  have hw (i : F.Ω × G.Ω) : word F G u i = G.word i.2 ++ u := rfl
  have hc : Frame A Y u Z k F G C (2*D) := by
    refine ⟨fun _ => trim_subset, ?_, fun i => (hp i.2).trim_loss _ _⟩
    intro i
    rw [hw]
    exact (hp i.2).trim_size a.size
  refine ⟨matrix A Y u F G C, fun _ _ => FiniteLaw.prob_nonneg _ _, ?_, hc.upper,
    ⟨F, C, hc, fun _ => le_rfl, fun _ _ => le_rfl⟩⟩
  intro x y
  by_cases hxy : x ∈ Y ∧ y ∈ Y
  swap
  · apply le_trans _ hr
    apply FiniteLaw.mean_le
    intro i
    exact (flag_of_false (show ¬adjacent A Y (word F G u i) (C i) x y from
      fun h => hxy ⟨h.1, h.2.1⟩)).le
  let V := fun z => if A.evalFrom z u ∈ Z then cell A Y u (A.evalFrom z u) else ∅
  have hv (z : Fin n) : (V z).card ≤ k := by
    unfold V
    split
    · exact (a.size _ ‹_›).le
    exact Nat.zero_le _
  rw [matrix, FiniteLaw.prob, FiniteLaw.mean_prod]
  apply F.law.mean_le
  intro i
  apply le_trans _ (ht x hxy.1 y hxy.2 V hv)
  apply G.law.mean_mono
  intro j
  apply flag_mono
  intro h
  rw [hw] at h
  obtain ⟨⟨_, hy, _, he, hz⟩, hd⟩ := (hp j).trim_adjacent h
  refine ⟨hd, ?_⟩
  rw [trim_agree h.1 h.2.2.2.2, trim_agree h.2.1
    (show A.evalFrom y (G.word j ++ u) ∈ C (i,j) by rw [← h.2.2.2.1]; exact h.2.2.2.2)]
  unfold V
  rw [ite_eq_left hz]
  exact mem_filter.mpr ⟨hy, he.symm⟩

/-- Randomly prepend v or the empty word with equal probabilities. -/
def advance (F : Draw ι) (v : List ι) : Draw ι where
  Ω := Bool × F.Ω
  finite := inferInstance
  law := FiniteLaw.fairCoin.prod F.law
  word i := if i.1 then F.word i.2 else v ++ F.word i.2

theorem step (s : Stage A Y u Z k G r L Q M) (hv : Completion A Y v π D) :
    Stage A Y u Z k G r (L + v.length) (Q + 2*D) (update M π) := by
  constructor
  · intro x y
    exact div_nonneg (add_nonneg (s.nonneg _ _) (s.nonneg _ _)) (by norm_num)
  · intro x y
    unfold update
    linarith only [s.peak x y, s.peak (π x) (π y)]
  · rw [mass_update]
    exact s.total
  obtain ⟨F, C, hc, hl, hm⟩ := s.realize
  let H : (advance F v).Ω × G.Ω → Finset (Fin n) := fun i =>
    let j := (i.1.2, i.2)
    if i.1.1 then C j else trim A Y v π (word F G u j) (C j)
  have hw (i : F.Ω) (j : G.Ω) :
      word (advance F v) G u ((false, i), j) = v ++ word F G u (i,j) := by
    simp [word, advance]
  refine ⟨advance F v, H, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨⟨b, i⟩, j⟩
    cases b
    · exact trim_subset.trans (hc.sub (i,j))
    exact hc.sub (i,j)
  · rintro ⟨⟨b, i⟩, j⟩
    cases b
    · rw [hw]
      exact hv.trim_size (hc.size (i,j))
    exact hc.size (i,j)
  · rintro ⟨⟨b, i⟩, j⟩
    have hh := hc.lost (i,j)
    cases b
    · have ht := hv.trim_loss (word F G u (i,j)) (C (i,j))
      change Z.card - (trim A Y v π (word F G u (i,j)) (C (i,j))).card ≤ _
      omega
    exact hh.trans (Nat.le_add_right _ _)
  · rintro ⟨b, i⟩
    cases b
    · simpa [advance, Nat.add_comm] using Nat.add_le_add_right (hl i) v.length
    exact (hl i).trans (Nat.le_add_right _ _)
  intro x y
  let g := fun (b : Bool) (i : F.Ω) (j : G.Ω) =>
    flag (adjacent A Y (word (advance F v) G u ((b,i),j)) (H ((b,i),j)) x y)
  rw [matrix, FiniteLaw.prob, FiniteLaw.mean_prod]
  change (FiniteLaw.fairCoin.prod F.law).mean
    (fun bi => G.law.mean (g bi.1 bi.2)) ≤ (M x y + M (π x) (π y)) / 2
  rw [FiniteLaw.mean_prod, FiniteLaw.mean_fairCoin]
  refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (by norm_num)
  · have hh := hm x y
    rw [matrix, FiniteLaw.prob, FiniteLaw.mean_prod] at hh
    exact hh
  have hh := hm (π x) (π y)
  rw [matrix, FiniteLaw.prob, FiniteLaw.mean_prod] at hh
  apply le_trans _ hh
  apply F.law.mean_mono
  intro i
  apply G.law.mean_mono
  intro j
  unfold g
  rw [hw]
  exact flag_mono fun ha => (hv.trim_adjacent ha).1

theorem mass_bound (s : Stage A Y u Z k G r L Q M) : mass M ≤ (k : ℝ)^2 * n := by
  refine s.total.trans ?_
  have hc : Z.card ≤ n := by simpa using card_le_univ Z
  rw [Nat.cast_mul, sq]
  gcongr
  exact Nat.sub_le _ _

end Stage

end Cerny.Diffuse
