module

public import Cerny.RecordsFibre
public import Cerny.SelectorPrivate

/-!
# Case B, Part 3.1. Deleting compulsory labels

The budget schedule is fixed in advance. At most K different candidates
are needed when the initial compulsory set has size at most K. A selected
suffix b has the same forced output p under every prefix v that fits in
the previous budget together with b.
-/

@[expose] public section

namespace DFA

universe u v

variable {α : Type u} {σ : Type v} [Fintype σ] [DecidableEq σ] (A : DFA α σ)

/-- Every full image up to the given budget contains some member of C. -/
def Compulsory (C : Finset σ) (T : ℕ) : Prop :=
  ∀ v : List α, v.length ≤ T → (C ∩ A.fullImage v).Nonempty

/-- A distinguished output persists through all affordable prefixes. -/
def ForcedHit (b : List α) (p : σ) (T : ℕ) : Prop :=
  ∀ v : List α, v.length + b.length ≤ T → p ∈ A.fullImage (v ++ b)

variable {A}

theorem ForcedHit.mem {b : List α} {p : σ} {T : ℕ}
    (h : A.ForcedHit b p T) (hb : b.length ≤ T) : p ∈ A.fullImage b := by
  simpa using h [] (by simpa using hb)

theorem Compulsory.nonempty {C : Finset σ} {T : ℕ}
    (h : A.Compulsory C T) : C.Nonempty := by
  obtain ⟨x, hx⟩ := h [] (Nat.zero_le _)
  exact ⟨x, (Finset.mem_inter.mp hx).1⟩

theorem Compulsory.select (T : ℕ → ℕ) {K i : ℕ} {C : Finset σ}
    (h : A.Compulsory C (T i)) (hc : C.card ≤ K) :
    ∃ j : ℕ, i ≤ j ∧ j < i + K ∧ ∃ (p : σ) (b : List α),
      b.length ≤ T (j + 1) ∧ A.ForcedHit b p (T j) := by
  induction K generalizing i C with
  | zero =>
    have hp := Finset.card_pos.mpr h.nonempty
    omega
  | succ k ih =>
    obtain ⟨p, hp⟩ := h.nonempty
    by_cases he : A.Compulsory (C.erase p) (T (i + 1))
    · have her : (C.erase p).card ≤ k := by rw [Finset.card_erase_of_mem hp]; omega
      obtain ⟨j, h₁, h₂, h₃⟩ := ih he her
      exact ⟨j, by omega, by omega, h₃⟩
    unfold Compulsory at he
    simp only [not_forall] at he
    obtain ⟨b, hb, hn⟩ := he
    refine ⟨i, le_rfl, by omega, p, b, hb, ?_⟩
    intro v hv
    obtain ⟨y, hy⟩ := h (v ++ b) (by rwa [List.length_append])
    obtain ⟨hyc, hyv⟩ := Finset.mem_inter.mp hy
    by_cases hxy : y = p
    · exact hxy ▸ hyv
    exfalso
    exact hn ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hxy, hyc⟩,
      A.fullImage_append_subset v b hyv⟩⟩

theorem PriceMinimizer.select {c : ℝ} {w : List α} (h : A.PriceMinimizer c w)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ * Fintype.card σ ≤ (A.rank w : ℝ))
    (hc : 0 ≤ c) (T : ℕ → ℕ) (hT : c * T 0 < 1) :
    ∃ j : ℕ, j < ⌈1 / δ⌉₊ ∧ ∃ (p : σ) (b : List α),
      b.length ≤ T (j + 1) ∧ A.ForcedHit b p (T j) := by
  obtain ⟨C, _, hsize, hmeet⟩ := h.exists_compulsory_of_density hδ hd
  have he : A.Compulsory C (T 0) := fun v hv => hmeet v
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hv) hc) hT)
  obtain ⟨j, _, hj, hrest⟩ := he.select T hsize
  exact ⟨j, by simpa using hj, hrest⟩

end DFA
