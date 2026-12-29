module

public import Cerny.CaseASequence
public import Cerny.RecordsFullResult

/-!
# G and L. Ordered return maps on the first chart

Only the middle word is charged. Both branches keep the same first
chart and the same limiting exponents. The low-count branch also
includes the physical return-loss estimate for the very same budget.
-/

@[expose] public section
noncomputable section

open Filter

universe u

namespace DFA

variable {ι : Type u} {n : ℕ} (A : DFA ι (Fin n)) (B : List ι)

def orderedReturns (H : ℕ) : Finset (↥(A.fullImage B) → Fin n) := by
  classical
  exact (A.shortMaps H).image (fun f x => A.evalFrom (f x.val) B)

theorem mem_orderedReturns {H : ℕ} {f : ↥(A.fullImage B) → Fin n} :
    f ∈ A.orderedReturns B H ↔
      ∃ v : List ι, v.length ≤ H ∧ (fun x : ↥(A.fullImage B) => A.evalFrom x.val (v ++ B)) = f := by
  classical
  rw [orderedReturns, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨v, hv, rfl⟩ := A.mem_shortMaps.mp hg
    exact ⟨v, hv, by funext x; rw [DFA.evalFrom_of_append]⟩
  rintro ⟨v, hv, rfl⟩
  exact ⟨_, A.mem_shortMaps.mpr ⟨v, hv, rfl⟩, by funext x; rw [DFA.evalFrom_of_append]⟩

end DFA

namespace Cerny.CaseASequence

variable {S : Sequence.{u}} (A : CaseASequence S)

def returnLog (p : ℝ) (i : ℕ) : ℝ :=
  Real.log (((S.A i).orderedReturns (A.q i).B (powerBudget (S.n i) p)).card : ℝ)

/-- Large ordered growth at one fixed exponent in the first interval. -/
structure LargeReturns (p : ℝ) : Prop where
  left : 2 < p
  right : p < A.D.p
  bound : ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop, (S.n i : ℝ) ^ (1 - γ) < A.returnLog p i

/-- One uniform power margin works for the count and every return loss. -/
structure SmallReturns (p γ : ℝ) : Prop where
  left : 2 < p
  right : p < A.D.p
  positive : 0 < γ
  bound : ∀ᶠ i in atTop, A.returnLog p i ≤ (S.n i : ℝ) ^ (1 - γ) ∧
    ∀ v : List (S.Letter i), v.length ≤ powerBudget (S.n i) p →
      (((S.A i).rank (A.q i).B -
        ((S.A i).act ((S.A i).fullImage (A.q i).B) (v ++ (A.q i).B)).card : ℕ) : ℝ) ≤
        (S.n i : ℝ) ^ (1 - γ)

theorem ordered_dichotomy {p : ℝ} (hp : 2 < p) (hu : p < A.D.p) :
    A.LargeReturns p ∨
      ∃ φ : ℕ → ℕ, ∃ hφ : StrictMono φ, ∃ γ : ℝ, (A.subseq hφ).SmallReturns p γ := by
  by_cases hg : ∀ γ : ℝ, 0 < γ → ∀ᶠ i in atTop, (S.n i : ℝ) ^ (1 - γ) < A.returnLog p i
  · exact Or.inl ⟨hp, hu, hg⟩
  right
  obtain ⟨β, hb⟩ := not_forall.mp hg
  have hb' := not_imp.mp hb
  have hf : ∃ᶠ i in atTop, A.returnLog p i ≤ (S.n i : ℝ) ^ (1 - β) := by
    intro hlim
    exact hb'.2 (hlim.mono fun _ hj => lt_of_not_ge hj)
  obtain ⟨φ, hφ, hbound⟩ := extraction_of_frequently_atTop hf
  let γ := min β (min ((p - 2) / 2) ((A.D.p - p) / 2))
  have he : 0 < γ :=
    lt_min hb'.1 (lt_min (half_pos (sub_pos.mpr hp)) (half_pos (sub_pos.mpr hu)))
  have hmin : γ ≤ min ((p - 2) / 2) ((A.D.p - p) / 2) := min_le_right _ _
  have hl : 2 + 2 * γ ≤ p := by linarith only [hmin.trans (min_le_left _ _)]
  have hh : p + 2 * γ ≤ A.D.p := by linarith only [hmin.trans (min_le_right _ _)]
  refine ⟨φ, hφ, γ, hp, hu, he, ?_⟩
  have ha := A.D.pos.trans A.D.drop
  filter_upwards [hφ.tendsto_atTop.eventually (A.routed.full_input ha he),
    hφ.tendsto_atTop.eventually A.routed.good,
    hφ.tendsto_atTop.eventually (A.routed.short p hp)] with i hdata hgood hshort
  obtain ⟨Ω, inst, w, W, H⟩ := hdata
  have hf' := H p hl hh
  refine ⟨(hbound i).trans (Real.rpow_le_rpow_of_exponent_le (S.real_size_one _)
    (sub_le_sub_left (show γ ≤ β from min_le_left _ _) 1)), ?_⟩
  intro v hv
  apply le_trans _ hf'.upper
  apply (Nat.cast_le (α := ℝ)).mpr
  apply hf'.loss
  change ((show List (S.Letter (φ i)) from v) ++ (A.q (φ i)).B).length ≤
    2 * powerBudget (S.n (φ i)) p
  rw [List.length_append, two_mul]
  exact Nat.add_le_add hv (hgood.duration.trans hshort)

variable {A : CaseASequence S} {p γ : ℝ} {φ : ℕ → ℕ}

theorem LargeReturns.subseq (H : A.LargeReturns p) (hφ : StrictMono φ) :
    (A.subseq hφ).LargeReturns p :=
  ⟨H.left, H.right, fun c hc => hφ.tendsto_atTop.eventually (H.bound c hc)⟩

theorem SmallReturns.subseq (H : A.SmallReturns p γ) (hφ : StrictMono φ) :
    (A.subseq hφ).SmallReturns p γ :=
  ⟨H.left, H.right, H.positive, hφ.tendsto_atTop.eventually H.bound⟩

end Cerny.CaseASequence
