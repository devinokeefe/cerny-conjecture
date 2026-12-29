module

public import Cerny.PhaseSlice
public import Cerny.RecordsLength

/-!
# B.3.4. A family of routed commands

The same proof treats both uses of tuple counting. The final suffix d
is empty for the first-coordinate mode and is the compression word for
the all-coordinate mode.
-/

@[expose] public section

namespace Cerny.Phase.Tuple

open Finset

variable {α Q I : Type*} [Fintype Q] [DecidableEq Q] {A : DFA α Q}
    {R : Finset Q} {b d : List α} {p : Q} {f J L : ℕ}

/-- Costs for f+1 fan branches, a route into R and a fixed suffix. -/
structure Routes (A : DFA α Q) (R : Finset Q) (b : List α) (p : Q)
    (d : List α) (J L f : ℕ) : Prop where
  strong : A.StronglyConnected
  sync : A.Synchronizing
  seed : R.Nonempty
  safe : A.Protected R (d.length + J)
  priv : A.Private (A.fullImage b) p (2 * J)
  fit : f * (2 * Fintype.card Q + b.length) + Fintype.card Q + d.length ≤ L
  short : L ≤ J

variable (h : Routes A R b p d J L f)

include h

theorem Routes.single (x : Q) :
    ∃ u : R → List α, (∀ a, (u a ++ d).length ≤ L) ∧
      (∀ a, A.evalFrom x (u a) = a.val) ∧
      ∀ a c, ∀ v : List α, v.length ≤ J →
        A.evalFrom x ((u a ++ d) ++ v) = A.evalFrom x ((u c ++ d) ++ v) → a = c := by
  choose u hu hl using fun a : R => h.strong.short_route x a.val
  refine ⟨u, ?_, hu, ?_⟩
  · intro a
    rw [List.length_append]
    have := hl a
    have := h.fit
    omega
  · intro a c v hv he
    rw [List.append_assoc, List.append_assoc, DFA.evalFrom_of_append,
      DFA.evalFrom_of_append A x (u c), hu, hu] at he
    exact Subtype.ext (h.safe (d ++ v) (by rw [List.length_append]; omega)
      a.property c.property he)

/-- B.3.4.3. The routes distinguish the first coordinate after every
continuation. When routes agree, the protected fan distinguishes the
second coordinate. -/
theorem Routes.pair {x y : Q} (hxy : A.Separated x y (2 * J)) :
    ∃ u : ↥R × Fin (f + 1) → List α, (∀ a, (u a ++ d).length ≤ L) ∧
      (∀ a, A.evalFrom x (u a) = a.1.val) ∧
      ∀ a c, ∀ v : List α, v.length ≤ J →
        A.evalFrom x ((u a ++ d) ++ v) = A.evalFrom x ((u c ++ d) ++ v) →
        A.evalFrom y ((u a ++ d) ++ v) = A.evalFrom y ((u c ++ d) ++ v) → a = c := by
  let F := f * (2 * Fintype.card Q + b.length)
  have hf : F + Fintype.card Q + d.length ≤ L := h.fit
  have hl := h.short
  obtain ⟨t, w, hw, ht, hi, _, hp⟩ := hxy.protected_fan h.strong h.sync h.priv
    le_rfl (i := f) (L := F) le_rfl (by omega)
  choose z hz hz' using fun a : R => h.strong.short_route t a.val
  let u (a : ↥R × Fin (f+1)) := w a.2 ++ z a.1
  have hu (a : ↥R × Fin (f+1)) : A.evalFrom x (u a) = a.1.val := by
    rw [show u a = w a.2 ++ z a.1 from rfl, DFA.evalFrom_of_append, ht, hz]
  refine ⟨u, ?_, hu, ?_⟩
  · intro a
    unfold u
    rw [List.length_append, List.length_append]
    have := hw a.2
    have := hz' a.1
    omega
  · rintro ⟨a,i⟩ ⟨c,k⟩ v hv hx hy
    simp only [DFA.evalFrom_of_append, hu] at hx
    have he : a = c := by
      apply Subtype.ext
      apply h.safe (d ++ v) (by rw [List.length_append]; omega) a.property c.property
      simpa only [DFA.evalFrom_of_append] using hx
    subst c
    have hm (l : Fin (f+1)) : A.evalFrom y (w l) ∈
        insert t (univ.image (fun j => A.evalFrom y (w j))) :=
      mem_insert_of_mem (mem_image_of_mem _ (mem_univ l))
    have hlen : (z a ++ d ++ v).length ≤ 2 * J - F := by
      rw [List.length_append, List.length_append]
      have := hz' a
      omega
    have he' : i = k := by
      apply hi
      apply hp (z a ++ d ++ v) hlen (hm i) (hm k)
      simpa only [u, DFA.evalFrom_of_append] using hy
    rw [he']

end Cerny.Phase.Tuple
