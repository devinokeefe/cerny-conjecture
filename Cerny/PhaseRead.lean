module

public import Cerny.PhaseSuite

/-!
# B.4. Exact cut identity from a private column
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase.Game

open Finset

variable {T α Q : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {F : Finset (Q → Q)} {G : Trial A T F}
    {m H L j W Z : ℕ} {w d : List α} {D E B : ℝ} {price : ℕ → ℝ}

omit [Fintype Q] in
lemma sum_flag_mem (S : Finset Q) (x : Q) :
    ∑ y ∈ S, flag (y = x) = flag (x ∈ S) := by
  by_cases hx : x ∈ S
  · rw [sum_eq_single_of_mem x hx, flag_of_true rfl, flag_of_true hx]
    exact fun _ _ h => flag_of_false h
  rw [flag_of_false hx]
  exact sum_eq_zero fun y hy => flag_of_false (fun he => hx (he ▸ hy))

omit [Fintype Q] in
lemma private_mem {S V : Finset Q} {x : Q} {v : List α}
    (hp : A.Private V x H) (hv : v.length ≤ H) (hs : S ⊆ V) :
    A.evalFrom x v ∈ A.act S v ↔ x ∈ S := by
  constructor
  · intro hh
    obtain ⟨y, hy, he⟩ := A.mem_act.mp hh
    exact (hp.2 _ hv y (hs hy) he) ▸ hy
  · exact fun hx => A.mem_act.mpr ⟨x,hx,rfl⟩

namespace Frame

variable (U : Frame G w d m H L j W Z)
    {g : Datum A (Origins A w) price E B} (Y : PrivateTest d H D g)

def single (hz : g.z.length ≤ Z) (i : Fin m) : Probe G m D where
  r := i.val + 1
  bound := i.isLt
  u := g.z ++ d
  J := fun s p => Y.J (A.act U.V (tail G s p i g.z)) (A.evalFrom G.p (tail G s p i g.z))
  secure := U.secure hz
  suffix := by
    intro s t p q h
    have he : tail G s p i g.z = tail G t q i g.z := by
      unfold tail
      rw [G.interval (p := p) (q := q) (s := s) (t := t)
        (a := i.val+1) (b := m) (fun l hl _ => h l hl)]
    dsimp only
    rw [he]
  energy := fun _ _ => Y.energy _ _

lemma active_subset (s : Fin m → F) (p : Pattern m T) (i : Fin m)
    (hi : p i ≠ none) :
    A.act G.R (block (G.commands s) p 0 (i.val+1)) ⊆ U.V := by
  rcases hp : p i with _ | ⟨a,b⟩
  · exact (hi hp).elim
  rw [block_step _ _ i (Nat.zero_le _), DFA.act_append]
  apply (A.act_subset_fullImage _ _).trans
  simp only [entry, hp]
  exact U.ends s i a b

include U in
lemma sum_origins (v : Path α W) (u : List α)
    (hp : A.Protected G.R (v.val ++ u).length) (f : Q → ℝ) :
    ∑ r : Origins A w, f (A.evalFrom (visit A w v r) u) =
      ∑ y ∈ A.act G.R (v.val ++ u), f y := by
  rw [U.base] at hp ⊢
  rw [DFA.act, sum_image (hp _ le_rfl)]
  simp only [visit, DFA.evalFrom_of_append]
  exact sum_coe_sort (A.fullImage w) (fun y => f (A.evalFrom (A.evalFrom y v.val) u))

/-- B.4.42. The reading equals precisely the binary occupancy plus the
noise. Privacy against the full set V excludes an accidental hit when
the marked output was absent at the cut. -/
theorem read (hz : g.z.length ≤ Z) (s : Fin m → F) (p : Pattern m T)
    (i : Fin m) (hi : p i ≠ none) (f : Q → ℝ)
    (hf : ∀ y ∈ A.act (A.act U.V (tail G s p i g.z)) d,
      f y = flag (y = A.evalFrom (A.evalFrom G.p (tail G s p i g.z)) d) +
        Y.J (A.act U.V (tail G s p i g.z)) (A.evalFrom G.p (tail G s p i g.z)) y) :
    ∑ r : Origins A w, f (A.evalFrom (visit A w (U.history s p) r) (g.z ++ d)) =
      flag (G.p ∈ A.act G.R (block (G.commands s) p 0 (i.val+1))) +
        (U.single Y hz i).value s p := by
  let v := tail G s p i g.z
  let a := block (G.commands s) p 0 (i.val+1)
  let S := A.act G.R a
  have hs : S ⊆ U.V := U.active_subset s p i hi
  have hv : (v ++ d).length ≤ H + m * L + Z := by
    have h : (block (G.commands s) p (i.val+1) m).length ≤ m * L :=
      (block_length p _ _ (U.rules s).len).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
    dsimp only [v, tail]
    rw [List.length_append, List.length_append]
    have hd := U.suffix
    omega
  have he : A.act G.R (run (G.commands s) p ++ (g.z ++ d)) = A.act S (v ++ d) := by
    unfold S
    rw [← DFA.act_append]
    dsimp only [run, a, v, tail]
    rw [block_split _ _ (Nat.zero_le (i.val+1)) i.isLt]
    simp only [List.append_assoc]
  have hsub : A.act S (v ++ d) ⊆ A.act (A.act U.V v) d := by
    rw [DFA.act_append]
    exact A.act_mono (A.act_mono hs v) d
  rw [U.sum_origins _ _ (U.secure hz s p)]
  change ∑ y ∈ A.act G.R (run (G.commands s) p ++ (g.z ++ d)), f y =
    flag (G.p ∈ S) + ∑ y ∈ A.act G.R (run (G.commands s) p ++ (g.z ++ d)),
      Y.J (A.act U.V v) (A.evalFrom G.p v) y
  rw [he, sum_congr rfl (fun y hy => hf y (hsub hy)), sum_add_distrib, sum_flag_mem,
    ← DFA.evalFrom_of_append, private_mem U.priv hv hs]

end Frame

end Cerny.Phase.Game
