module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin

/-!
# Counting arrays with prescribed pairs of values

The incidence count behind the Natarajan dimension bound in (68).
A family of arrays admits an injection into its realized patterns.
The construction records one ordered pair for each branching position.
-/

@[expose] public section
noncomputable section

namespace Cerny.Prescribed

open Finset Function

universe u v

variable {α : Type u} {β : Type v} [DecidableEq α] [DecidableEq β]

private def Pattern (S : Finset α) (F : Finset (α → β))
    (P : Finset (α × β × β)) : Prop :=
  ∀ b : α → Bool, ∃ f ∈ F, ∀ t ∈ P, t.1 ∈ S ∧ t.2.1 ≠ t.2.2 ∧
    f t.1 = (if b t.1 then t.2.1 else t.2.2)

private def extendAt (i : α) (z : Option (β × β)) (P : Finset (α × β × β)) :=
  match z with
  | none => P
  | some p => insert (i, p) P

private theorem extendAt_inj {i : α} {z w : Option (β × β)} {P Q : Finset (α × β × β)}
    (hp : ∀ p, (i,p) ∉ P) (hq : ∀ p, (i,p) ∉ Q)
    (he : extendAt i z P = extendAt i w Q) : z = w ∧ P = Q := by
  cases z with
  | none =>
    cases w with
    | none => exact ⟨rfl,he⟩
    | some p =>
      change P = insert (i,p) Q at he
      exact (hp p (he.symm ▸ mem_insert_self ..)).elim
  | some p =>
    cases w with
    | none =>
      change insert (i,p) P = Q at he
      exact (hq p (he ▸ mem_insert_self ..)).elim
    | some q =>
      change insert (i,p) P = insert (i,q) Q at he
      have h : (i,p) ∈ insert (i,q) Q := he ▸ mem_insert_self ..
      have heq := (mem_insert.mp h).resolve_right (hq p)
      have : p = q := congrArg Prod.snd heq
      subst q
      exact ⟨rfl, (erase_insert (hp p)).symm.trans
        ((congrArg (fun R => R.erase (i,p)) he).trans (erase_insert (hq p)))⟩

variable [Fintype α]

private theorem patterns (S : Finset α) (F : Finset (α → β))
    (hfix : ∀ f ∈ F, ∀ g ∈ F, ∀ i ∉ S, f i = g i) :
    ∃ e : (α → β) → Finset (α × β × β),
      Set.InjOn e F ∧ ∀ f ∈ F, Pattern S F (e f) := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    refine ⟨fun _ => ∅, ?_, ?_⟩
    · intro f hf g hg _
      funext i
      exact hfix f hf g hg i (notMem_empty _)
    · intro f hf b
      exact ⟨f, hf, fun _ ht => (notMem_empty _ ht).elim⟩
  | @insert i S hi ih =>
    by_cases hem : F = ∅
    · subst F
      exact ⟨fun _ => ∅, fun _ hf => (notMem_empty _ hf).elim,
        fun _ hf => (notMem_empty _ hf).elim⟩
    obtain ⟨f₀, _⟩ := nonempty_iff_ne_empty.mpr hem
    let drop : (α → β) → α → β := fun f => update f i (f₀ i)
    let G := F.image drop
    have hc : ∀ g, ∃ a : β, g ∈ G → update g i a ∈ F := by
      intro g
      by_cases hg : g ∈ G
      · obtain ⟨f, hf, rfl⟩ := mem_image.mp hg
        refine ⟨f i, fun _ => ?_⟩
        simpa only [drop, update_idem, update_eq_self] using hf
      · exact ⟨f₀ i, fun h => (hg h).elim⟩
    let first (g : α → β) := (hc g).choose
    let D (z : Option (β × β)) := G.filter fun g =>
      ∀ a b, z = some (a,b) → a ≠ b ∧ update g i a ∈ F ∧ update g i b ∈ F
    have hD (z : Option (β × β)) :
        ∀ f ∈ D z, ∀ g ∈ D z, ∀ j ∉ S, f j = g j := by
      intro f hf g hg j hj
      obtain ⟨s, hs, rfl⟩ := mem_image.mp (mem_filter.mp hf).1
      obtain ⟨t, ht, rfl⟩ := mem_image.mp (mem_filter.mp hg).1
      by_cases he : j = i
      · simp only [he, drop, update_self]
      · simp only [drop, update_apply, ite_eq_right he]
        exact hfix s hs t ht j (by simpa only [mem_insert, he, false_or] using hj)
    let e z := (ih (D z) (hD z)).choose
    have hE z : Set.InjOn (e z) (D z) ∧ ∀ f ∈ D z, Pattern S (D z) (e z f) :=
      (ih (D z) (hD z)).choose_spec
    let tag (f : α → β) : Option (β × β) :=
      if first (drop f) = f i then none else some (first (drop f), f i)
    have ht (f) (hf : f ∈ F) : drop f ∈ D (tag f) := by
      have hg : drop f ∈ G := mem_image_of_mem _ hf
      refine mem_filter.mpr ⟨hg, ?_⟩
      intro a b hab
      unfold tag at hab
      split at hab
      · contradiction
      · rename_i h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hab)
        exact ⟨h, (hc (drop f)).choose_spec hg,
          by simpa only [drop, update_idem, update_eq_self] using hf⟩
    let E (f : α → β) := e (tag f) (drop f)
    have hE' f (hf : f ∈ F) : Pattern S (D (tag f)) (E f) :=
      (hE _).2 _ (ht f hf)
    have hmiss f (hf : f ∈ F) : ∀ p, (i,p) ∉ E f := by
      obtain ⟨g, _, hg⟩ := hE' f hf (fun _ => true)
      exact fun p hp => hi (hg (i,p) hp).1
    refine ⟨fun f => extendAt i (tag f) (E f), ?_, ?_⟩
    · intro f hf g hg he
      obtain ⟨hz, hr⟩ := extendAt_inj (hmiss f hf) (hmiss g hg) he
      unfold E at hr
      rw [hz] at hr
      have hd : drop f = drop g :=
        (hE _).1 (by rw [← hz]; exact ht f hf) (ht g hg) hr
      have hv : f i = g i := by
        unfold tag at hz
        rw [hd] at hz
        split at hz <;> split at hz
        · exact ‹first (drop g) = f i›.symm.trans ‹first (drop g) = g i›
        · contradiction
        · contradiction
        · exact (Prod.mk.inj (Option.some.inj hz)).2
      simpa only [drop, update_idem, update_eq_self] using
        (congrArg₂ (fun w a => update w i a) hd hv)
    · intro f hf b
      obtain ⟨g, hg, hp⟩ := hE' f hf b
      have hrest (a : β) : ∀ t ∈ E f, t.1 ∈ insert i S ∧ t.2.1 ≠ t.2.2 ∧
          update g i a t.1 = (if b t.1 then t.2.1 else t.2.2) := by
        intro t h
        obtain ⟨hm, hn, he⟩ := hp t h
        have ht : t.1 ≠ i := fun hti => hi (hti ▸ hm)
        exact ⟨mem_insert_of_mem hm, hn, by simpa only [update_apply, ite_eq_right ht] using he⟩
      change ∃ w ∈ F, ∀ t ∈ extendAt i (tag f) (E f), _
      rcases htag : tag f with _|⟨a,c⟩
      · exact ⟨_, (hc g).choose_spec (mem_filter.mp hg).1, hrest (first g)⟩
      · obtain ⟨hne, ha, hc'⟩ := (mem_filter.mp hg).2 a c htag
        refine ⟨update g i (if b i then a else c), by split <;> assumption, ?_⟩
        intro t h
        rcases mem_insert.mp h with h|h
        · subst t
          exact ⟨mem_insert_self .., hne, update_self ..⟩
        · exact hrest _ t h

private theorem encode_small {δ : Type*} (P : Finset δ) (k : ℕ) :
    ∃ g : Fin k → Option δ, P.card ≤ k → ∀ t, t ∈ P ↔ ∃ j, g j = some t := by
  classical
  by_cases hk : P.card ≤ k
  · have h : Fintype.card P ≤ Fintype.card (Fin k) := by
      simpa only [Fintype.card_coe, Fintype.card_fin] using hk
    obtain ⟨e⟩ := Embedding.nonempty_of_card_le h
    let g (j : Fin k) := if p : ∃ x : P, e x = j then some (p.choose.val) else none
    refine ⟨g, fun _ t => ⟨?_, ?_⟩⟩
    · intro ht
      let x : P := ⟨t,ht⟩
      have hp : ∃ y : P, e y = e x := ⟨x,rfl⟩
      refine ⟨e x, ?_⟩
      unfold g
      rw [dite_eq_left hp, e.injective hp.choose_spec]
    · rintro ⟨j,hj⟩
      unfold g at hj
      split at hj
      · rename_i p
        rw [← Option.some.inj hj]
        exact p.choose.property
      · contradiction
  · exact ⟨fun _ => none, fun h => (hk h).elim⟩

variable [Fintype β]

/-- If the array count exceeds the cost of k position-value-value triples,
there are at least k coordinates with two independently prescribed values. -/
theorem choices (F : Finset (α → β)) (k : ℕ)
    (h : (1 + Fintype.card α * Fintype.card β ^ 2) ^ k < F.card) :
    ∃ (S : Finset α) (x y : α → β), k ≤ S.card ∧ x ∈ F ∧ y ∈ F ∧
      (∀ i ∈ S, x i ≠ y i) ∧
      (∀ b : α → Bool, ∃ f ∈ F, ∀ i ∈ S, f i = if b i then x i else y i) := by
  classical
  obtain ⟨e, he, hpat⟩ := patterns univ F
    (fun _ _ _ _ i hi => (hi (mem_univ i)).elim)
  have hex : ∃ f ∈ F, k ≤ (e f).card := by
    by_contra! hn
    let g (f : α → β) := (encode_small (e f) k).choose
    have hinj : Set.InjOn g F := by
      intro f hf f' hf' heq
      apply he hf hf'
      ext t
      have hg (u) (hu : u ∈ F) : t ∈ e u ↔ ∃ j, g u j = some t :=
        (encode_small (e u) k).choose_spec (hn u hu).le t
      rw [hg f hf, hg f' hf', heq]
    have hle := Finset.card_le_card_of_injOn (s := F)
      (t := univ) g (fun _ _ => mem_univ _) hinj
    apply (not_le_of_gt h)
    simpa only [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_option,
      Fintype.card_prod, pow_two, Nat.add_comm] using hle
  obtain ⟨f, hf, hk⟩ := hex
  obtain ⟨x, hx, hx'⟩ := hpat f hf (fun _ => true)
  obtain ⟨y, hy, hy'⟩ := hpat f hf (fun _ => false)
  have ex (t) (ht : t ∈ e f) : x t.1 = t.2.1 := (hx' t ht).2.2
  have ey (t) (ht : t ∈ e f) : y t.1 = t.2.2 := (hy' t ht).2.2
  have hinj : Set.InjOn Prod.fst (e f : Set (α × β × β)) := by
    intro s hs t ht heq
    exact Prod.ext heq (Prod.ext
      ((ex s hs).symm.trans ((congrArg x heq).trans (ex t ht)))
      ((ey s hs).symm.trans ((congrArg y heq).trans (ey t ht))))
  refine ⟨(e f).image Prod.fst, x, y, ?_, hx, hy, ?_, ?_⟩
  · rw [card_image_of_injOn hinj]
    exact hk
  · intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [ex t ht, ey t ht]
    exact (hx' t ht).2.1
  · intro b
    obtain ⟨u, hu, hp⟩ := hpat f hf b
    refine ⟨u, hu, ?_⟩
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hi
    rw [ex t ht, ey t ht]
    exact (hp t ht).2.2

end Cerny.Prescribed
