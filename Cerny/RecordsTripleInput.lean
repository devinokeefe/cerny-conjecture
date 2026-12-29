module

public import Cerny.RecordsWeightInput

/-! # Ratio three. The common tree and the physical terminal tests. -/

@[expose] public section
noncomputable section

namespace Cerny.Triple

open Stat Diffuse Rowan

universe u

variable {n K B L : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y X Z U : Finset (Fin n)} {G F : Draw ι} {e d r M E : ℝ}
    {b h D w : List ι} {ρ ρ' : Fin n → ℝ}

/-- First tree (2)–(5). G supplies fresh tree edges. The terminal partition
is selected using a separate law after the marker is fixed. -/
structure Data (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (G : Draw ι)
    (ρ ρ' : Fin n → ℝ) (Z B₀ : Finset (Fin n)) (h : List ι) (B K : ℕ) (e d : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ρ x
  nonneg' : ∀ x, 0 ≤ ρ' x
  outside : ∀ x ∉ Y, ρ x = 0
  outside' : ∀ x ∉ Y, ρ' x = 0
  positive : 0 < K
  floor : ∀ x ∈ Z, 1 / (K:ℝ) ≤ ρ' x
  inside : Z ⊆ Y
  image : A.act Y h ⊆ Z
  bad : B₀ ⊆ Y
  size : ((B₀.card:ℝ) ≤ e * n)
  close : ∀ x ∈ Y, x ∉ B₀ → |ρ x - 1/3| < 1/100
  single : ∀ x ∈ Y, x ∉ B₀ →
    G.law.prob (fun i => (cell A Y (G.word i) x).card ≠ 1) ≤ e
  hit : ∀ S ⊆ Y, (∑ x ∈ S, ρ x) ≤ 2 → ∀ y ∈ Y,
    G.law.prob (fun i => A.evalFrom y (G.word i) ∈ S) ≤ d / n
  avoid : ∀ S ⊆ Y, (∑ x ∈ S, ρ x) ≤ 2 →
    G.law.prob (fun i => ∃ y ∈ B₀, A.evalFrom y (G.word i) ∈ S) ≤ e
  returns : ∀ i, A.act Y (G.word i) ⊆ Y
  room : ∀ i, (G.word i).length ≤ B
  short : h.length ≤ B
  loss : ∀ i, (↑(Y.card - (A.act Y (G.word i)).card) : ℝ) ≤ e * n
  defect : (↑(Y.card - (A.act Y h).card) : ℝ) ≤ e * n

/-- Terminal families, with exact restrictions to Y and per-realization tests. -/
structure Terminal (A : DFA ι (Fin n)) (Y : Finset (Fin n)) (D : List ι)
    (ρ ρ' : Fin n → ℝ) {Ω : Type} [Fintype Ω] (p : FiniteLaw Ω)
    (C : Ω → Finset (Finset (Fin n))) (L : ℕ) (M E e : ℝ) : Prop where
  mem : ∀ i, ∀ T ∈ C i, T ⊆ Y
  card : ∀ i, ∀ T ∈ C i, T.card = 3
  disjoint : ∀ i, (C i : Set (Finset (Fin n))).PairwiseDisjoint id
  actual : ∀ i, ∀ T ∈ C i, ∃ w z, T = cell A Y (w ++ D) z
  miss : ∀ i, (↑(Y.card - 3*(C i).card) : ℝ) ≤ M
  pair : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y →
    p.prob (fun i => ∃ T ∈ C i, x ∈ T ∧ y ∈ T) ≤ e
  test : ∀ i, ∀ v : List ι, v.length ≤ L → A.act Y v ⊆ Y →
    ∑ T ∈ C i, |(∑ x ∈ A.hits Y v T, ρ x) - 1| ≤ E
  test' : ∀ i, ∀ v : List ι, v.length ≤ L → A.act Y v ⊆ Y →
    ∑ T ∈ C i, |(∑ x ∈ A.hits Y v T, ρ' x) - 1| ≤ E

end Cerny.Triple

