module

public import Cerny.ChartLazy
public import Cerny.CorrectionTV
public import Cerny.PhaseSetup

/-!
# Case B, Part 6.1. Whole-map laws and short representatives

Use one representative for each realizable short map. This keeps the
sample and strategy types finite independently of the alphabet. The
insertion norm is the full ℓ¹ norm used by the correction argument.
-/

@[expose] public section

noncomputable section

namespace Cerny

variable {α σ Ω I : Type*} [Fintype σ] [DecidableEq σ] [Fintype Ω] [Fintype I]

def mapOutput (A : DFA α σ) (d : FiniteLaw Ω) (G : Ω → List α) (h : List α) :
    FiniteLaw (σ → σ) :=
  d.transport (fun i x => A.evalFrom x (h ++ G i))

theorem insertion_eq_lone (A : DFA α σ) (d : FiniteLaw Ω) (G : Ω → List α) (h u : List α) :
    insertionDistance A d G h u = (mapOutput A d G h).lone (mapOutput A d G (h ++ u)) :=
  rfl

theorem mapOutput_congr {A : DFA α σ} (d : FiniteLaw Ω) (G : Ω → List α)
    {h h' : List α} (hh : ∀ x, A.evalFrom x h = A.evalFrom x h') :
    mapOutput A d G h = mapOutput A d G h' := by
  unfold mapOutput
  simp only [DFA.evalFrom_of_append, hh]

theorem insertion_congr {A : DFA α σ} (d : FiniteLaw Ω) (G : Ω → List α)
    {h h' u u' : List α} (hh : ∀ x, A.evalFrom x h = A.evalFrom x h')
    (hu : ∀ x, A.evalFrom x u = A.evalFrom x u') :
    insertionDistance A d G h u = insertionDistance A d G h' u' := by
  simp only [insertionDistance, DFA.evalFrom_of_append, hh, hu]

def lazyWords (U : I → List α) (G : Ω → List α) (i : (Bool × I) × Ω) : List α :=
  (if i.1.1 then U i.1.2 else []) ++ G i.2

omit [Fintype I] [Fintype Ω] in
theorem lazyWords_length {U : I → List α} {G : Ω → List α} {L K : ℕ}
    (hu : ∀ i, (U i).length ≤ L) (hg : ∀ i, (G i).length ≤ K) (i : (Bool × I) × Ω) :
    (lazyWords U G i).length ≤ K + L := by
  unfold lazyWords
  rw [List.length_append, add_comm K L]
  apply Nat.add_le_add _ (hg i.2)
  split
  · exact hu _
  exact Nat.zero_le _

theorem mapOutput_lazy (A : DFA α σ) (d : FiniteLaw Ω) (G : Ω → List α)
    (q : FiniteLaw I) (U : I → List α) (h : List α) :
    mapOutput A ((FiniteLaw.fairCoin.prod q).prod d) (lazyWords U G) h =
      (FiniteLaw.fairCoin.prod q).mixture (FiniteLaw.coinChoice (mapOutput A d G h)
        (fun i => mapOutput A d G (h ++ U i))) := by
  apply FiniteLaw.eq_of_wt_eq
  funext t
  simp only [mapOutput, FiniteLaw.wt_transport, FiniteLaw.mean_prod, FiniteLaw.wt_mixture,
    FiniteLaw.mean_fairCoin, FiniteLaw.coinChoice, lazyWords, ite_true, Bool.false_eq_true,
    ite_false, List.nil_append, List.append_assoc, FiniteLaw.mean_const]

variable {n : ℕ}

theorem exists_short_menu (A : DFA α (Fin n)) (T : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (U : I → List α),
      (∀ i, (U i).length ≤ T) ∧
      ∀ u : List α, u.length ≤ T → ∃ i, ∀ x, A.evalFrom x u = A.evalFrom x (U i) := by
  let I := ↥(A.shortMaps T)
  choose U hlen he using fun i : I => A.mem_shortMaps.mp i.property
  refine ⟨I, inferInstance, (A.shortMaps_nonempty T).coe_sort, U, hlen, ?_⟩
  intro u hu
  let i : I := ⟨_, A.mem_shortMaps.mpr ⟨u, hu, rfl⟩⟩
  exact ⟨i, fun x => (congrFun (he i) x).symm⟩

theorem mapOutput_entropy_le (A : DFA α (Fin n)) (d : FiniteLaw Ω) (G : Ω → List α)
    {T : ℕ} (h : List α) (hT : ∀ i, h.length + (G i).length ≤ T) :
    (mapOutput A d G h).entropy ≤ Real.log (A.shortMaps T).card := by
  apply FiniteLaw.entropy_le_log_card _ _ (A.shortMaps_nonempty T)
  intro t ht
  by_contra hn
  have he : ∀ i, (fun x => A.evalFrom x (h ++ G i)) ≠ t :=
    fun i hi => hn (A.mem_shortMaps.mpr ⟨_, by rw [List.length_append]; exact hT i, hi⟩)
  exact ht.ne' (transport_wt_zero_of_not_realized _ _ _ he)

end Cerny
