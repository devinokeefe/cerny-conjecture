module

public import Cerny.PhaseCode

/-!
# B.4. Exact decoding and the order of quantifiers

Each prepared sample receives its own schedule. A single deterministic datum is
then chosen against the joint prior on the resulting endpoints and all fair
bits. It suffices that for this fixed datum at least half the samples admit
suffix decoding. No sample needs to work simultaneously for every datum.
-/

@[expose] public section

noncomputable section

namespace Cerny.Phase

open Finset Real

variable {n k : ℕ} {Z : Type*}

/-- Membership at each binary cut. -/
abbrev Cuts (k : ℕ) := Fin k → Bits k → Bool

def bitValue (a : Bool) : ℝ := if a then 1 else 0

/-- The record together with later bits determines the cut. -/
def Decodes (encode : Bits k → Z) (A : Cuts k) : Prop :=
  ∀ i b c, encode b = encode c → (∀ j, i < j → b j = c j) → A i b = A i c

/-- Unnormalized covariance with a fair sign. -/
def corr (A : Cuts k) (i : Fin k) : ℝ :=
  ∑ b, signBit i b * bitValue (A i b)

/-- The absolute difference of the two conditional cut probabilities is ≥ τ.
Each branch represents one half of all bit strings. -/
def Advantage (A : Cuts k) (τ : ℝ) : Prop :=
  ∀ i, (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤ |corr A i|

open scoped Classical in
def decoded (encode : Bits k → Z) (A : Cuts k) (i : Fin k) (z : Z) (b : Bits k) : Bool :=
  decide (∃ c, encode c = z ∧ (∀ j, i < j → c j = b j) ∧ A i c = true)

lemma decoded_suffix (encode : Bits k → Z) (A : Cuts k) (i : Fin k) (z : Z)
    (b c : Bits k) (h : ∀ j, i < j → b j = c j) :
    decoded encode A i z b = decoded encode A i z c := by
  classical
  have he (d : Bits k) : (∀ j, i < j → d j = b j) ↔ (∀ j, i < j → d j = c j) :=
    ⟨fun hd j hj => (hd j hj).trans (h j hj),
      fun hd j hj => (hd j hj).trans (h j hj).symm⟩
  simp [decoded, he]

lemma decoded_true {encode : Bits k → Z} {A : Cuts k}
    (h : Decodes encode A) (i : Fin k) (b : Bits k) :
    decoded encode A i (encode b) b = A i b := by
  classical
  apply Bool.eq_iff_iff.mpr
  rw [decoded, decide_eq_true_iff]
  constructor
  · rintro ⟨c, hc, hc', ha⟩
    exact (h i c b hc hc').symm.trans ha
  · exact fun ha => ⟨b, rfl, fun _ _ => rfl, ha⟩

/-- Pick the sign of the advantage at each cut, before the bits are drawn. -/
def decoder (encode : Bits k → Z) (A : Cuts k) (i : Fin k) (z : Z) (b : Bits k) : ℝ :=
  (if corr A i < 0 then -1 else 1) * bitValue (decoded encode A i z b)

lemma decoder_suffix (encode : Bits k → Z) (A : Cuts k) :
    SuffixDecoder (decoder encode A) := by
  intro i z b c h
  unfold decoder
  rw [decoded_suffix encode A i z b c h]

lemma decoder_abs (encode : Bits k → Z) (A : Cuts k) (i : Fin k) (z : Z) (b : Bits k) :
    |decoder encode A i z b| ≤ 1 := by
  unfold decoder
  split <;> cases decoded encode A i z b <;> simp [bitValue]

lemma decoder_advantage {encode : Bits k → Z} {A : Cuts k} (h : Decodes encode A)
    {τ : ℝ} (ha : Advantage A τ) (i : Fin k) :
    (Fintype.card (Bits k) : ℝ) * (τ / 2) ≤ ∑ b, signBit i b * decoder encode A i (encode b) b := by
  apply (ha i).trans
  simp_rw [decoder, decoded_true h i]
  by_cases hi : corr A i < 0
  · simp only [ite_eq_left hi, abs_of_neg hi]
    simp [corr, sum_neg_distrib]
  · simp only [ite_eq_right hi, abs_of_nonneg (not_lt.mp hi)]
    simp [corr]

/-- B.4.9. Exact determinacy of each cut given the record and all strictly
later bits implies a lower bound on the total loss at one sample. -/
theorem decoding_loss (hn : 0 < n) (encode : Bits k → Record n) {A : Cuts k}
    (h : Decodes encode A) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) (ha : Advantage A τ) :
    (Fintype.card (Bits k) : ℝ) * (k * τ ^ 2 / 32) ≤
      (Fintype.card (Bits k) : ℝ) + 2 * log (n + 1) * ∑ b, recordLoss (encode b) :=
  decoder_loss_lower hn encode (decoder_suffix encode A) (decoder_abs encode A)
    ht ht' (decoder_advantage h ha)

lemma recordLoss_nonneg (z : Record n) : 0 ≤ recordLoss z :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- B.4.10. A single prior-dependent datum suffices. The bound is stated for
finite sums over the successful samples rather than conditional probabilities.
The sample set X may be any nonempty finite type. -/
theorem decoding_prior_bound {X : Type*} [Fintype X] [Nonempty X]
    (hn : 0 < n) (encode : X → Bits k → Record n) (A : X → Cuts k)
    {τ D : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) (ha : ∀ x, Advantage (A x) τ)
    (good : Finset X) (hmass : Fintype.card X ≤ 2 * good.card)
    (h : ∀ x ∈ good, Decodes (encode x) (A x))
    (hloss : ∑ x, ∑ b, recordLoss (encode x b) ≤
      (Fintype.card X : ℝ) * Fintype.card (Bits k) * D) :
    k * τ ^ 2 / 32 ≤ 2 * (1 + 2 * log (n + 1) * D) := by
  let m : ℝ := Fintype.card (Bits k)
  let N : ℝ := Fintype.card X
  let c : ℝ := 2 * log (n + 1)
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hcard : N ≤ 2 * (good.card : ℝ) := by unfold N; exact_mod_cast hmass
  have hgood : (good.card : ℝ) * (m * (k * τ ^ 2 / 32)) ≤
      ∑ x, (m + c * ∑ b, recordLoss (encode x b)) := by
    calc
      _ = ∑ _ ∈ good, m * (k * τ ^ 2 / 32) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ good, (m + c * ∑ b, recordLoss (encode x b)) := by
        exact sum_le_sum fun x hx => decoding_loss hn (encode x) (h x hx) ht ht' (ha x)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ good) fun x _ _ =>
          add_nonneg hm.le (mul_nonneg hc (sum_nonneg fun _ _ => recordLoss_nonneg _))
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hgood
  have hupper := hgood.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hloss hc))
  apply le_of_mul_le_mul_left _ (mul_pos hN hm)
  calc
    _ = N * (m * (k * τ ^ 2 / 32)) := by ring
    _ ≤ (2 * (good.card : ℝ)) * (m * (k * τ ^ 2 / 32)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ ≤ 2 * (N * m + c * (N * m * D)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hupper (by norm_num)
    _ = _ := by unfold c; ring


/-- B.4.11. Explicit numerical separation. We will take R = n^(θ/8), at least 200,
D ≤ n^(17θ/4), j ≤ n^(θ/8), k ≥ n^(5θ), and log(n+1) ≤ n^(θ/4). -/
theorem information_separation {R j D : ℝ} (hR : 200 ≤ R)
    (hj : 0 < j) (hj' : j ≤ R) (hk : R ^ 40 ≤ (k : ℝ))
    (hlog : log (n + 1 : ℝ) ≤ R ^ 2) (hD : D ≤ R ^ 34) :
    2 * (1 + 2 * log (n + 1 : ℝ) * D) < k * (1 / (12 * j)) ^ 2 / 32 := by
  have hr : 0 < R := by linarith
  have hlog₀ : 0 ≤ log (n + 1 : ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hlogD : 2 * log (n + 1 : ℝ) * D ≤ 2 * R ^ 2 * R ^ 34 :=
    (mul_le_mul_of_nonneg_left hD (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity))
  have h₁ : 1 ≤ R ^ 36 := one_le_pow₀ (by linarith : 1 ≤ R)
  calc
    _ ≤ 6 * R ^ 36 := by linarith
    _ < R ^ 40 * (1 / (12 * R)) ^ 2 / 32 := by
      have h₂ : 27648 < R ^ 2 := by nlinarith
      have h₃ := mul_lt_mul_of_pos_right h₂ (by positivity : 0 < R ^ 38)
      field_simp
      linarith
    _ ≤ _ := by gcongr

/-- A datum can be chosen after being given any uniform finite prior,
allowing repeated histories. X itself is allowed to be the space of
successful samples times all fair bit strings. -/
def PriorEstimate {S Γ : Type*} (test : Γ → S → Record n) (D : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] [Nonempty X] (s : X → S),
    ∃ g : Γ, ∑ x, recordLoss (test g (s x)) ≤ (Fintype.card X : ℝ) * D

/-- B.4.12. No simultaneous choice of a short-record estimate and many decodable
phases exists. The sample-dependent histories and cuts are fixed first. The
good sample set may then depend on the chosen datum. -/
theorem phase_obstruction {S Γ : Type*} {X : Type} [Fintype X] [Nonempty X]
    (hn : 0 < n) (history : X → Bits k → S) (cuts : X → Cuts k)
    {test : Γ → S → Record n} {D R j : ℝ} (hprior : PriorEstimate test D)
    (hR : 200 ≤ R) (hj : 1 ≤ j) (hj' : j ≤ R) (hk : R ^ 40 ≤ (k : ℝ))
    (hlog : log (n + 1 : ℝ) ≤ R ^ 2) (hD : D ≤ R ^ 34)
    (ha : ∀ x, Advantage (cuts x) (1 / (12 * j)))
    (hdec : ∀ g, ∃ good : Finset X, Fintype.card X ≤ 2 * good.card ∧
      ∀ x ∈ good, Decodes (fun b => test g (history x b)) (cuts x)) : False := by
  obtain ⟨g, hg⟩ := hprior (X × Bits k) (fun y => history y.1 y.2)
  obtain ⟨good, hmass, hgood⟩ := hdec g
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul] at hg
  have hj₀ : 0 < j := by linarith
  have ht : 0 ≤ 1 / (12 * j) := by positivity
  have ht' : 1 / (12 * j) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h := decoding_prior_bound hn (fun x b => test g (history x b)) cuts
    ht ht' ha good hmass hgood hg
  exact (information_separation hR hj₀ hj' hk hlog hD).not_ge h

end Cerny.Phase
