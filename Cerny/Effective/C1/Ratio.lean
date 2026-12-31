module

public import Cerny.Main

/-!
# Integer ratio of two flat lengths

Two lengths whose minimal ranks are
flat over a quadratic comparison have a rank ratio close to an integer. The input is
O'Keefe's finite `DFA.WordComparison.ratio_witness` with the block comparison of coefficient
`1 - 2^{-J}`.
-/

@[expose] public section

namespace Cerny.Effective.C1

open Cerny

universe u

/-- The arithmetic of Lemma 3.4: the witness inequality forces `X` near a multiple of `Z`. -/
theorem ratio_arith {X Z e η : ℝ} (k : ℕ) (hZ0 : 0 < Z) (hZX : Z ≤ X) (hX1 : X ≤ 1)
    (he0 : 0 ≤ e) (he : e ≤ η / 4) (hηZ : η ≤ Z / 2)
    (hk1 : (k : ℝ) * Z ≤ (1 - e) * X) (hk2 : (1 - e) * X < (k + 1) * Z)
    (hw : ((1 - e) * X - k * Z) * ((k + 1) * Z - X) ≤ 2 * (k + 1) * X * η) :
    ∃ k' : ℕ, |X - k' * Z| ≤ 17 * η / Z ^ 2 := by
  have hX0 : 0 < X := lt_of_lt_of_le hZ0 hZX
  have hη0 : 0 ≤ η := by linarith
  have hZ1 : Z ≤ 1 := hZX.trans hX1
  have hZ2 : Z ^ 2 ≤ 1 := by nlinarith
  have hZ2p : 0 < Z ^ 2 := by positivity
  have hq : (k : ℝ) * Z ≤ X := by nlinarith
  have hk : ((k : ℝ) + 1) * Z ≤ 2 * X := by linarith
  have hη4 : η / 4 ≤ η / Z ^ 2 := div_le_div_of_nonneg_left hη0 hZ2p (by linarith)
  -- the right side of the witness is at most `4 X^2 η / Z`
  have hw' : ((1 - e) * X - k * Z) * ((k + 1) * Z - X) * Z ≤ 4 * X ^ 2 * η := by
    have := mul_le_mul_of_nonneg_right hw hZ0.le
    have h2 : 2 * ((k : ℝ) + 1) * X * η * Z ≤ 4 * X ^ 2 * η := by
      have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ 2 * X * η)
      nlinarith
    linarith
  by_cases hg2 : ((k : ℝ) + 1) * Z - X ≤ 0
  · refine ⟨k + 1, ?_⟩
    rw [abs_le]
    push_cast
    have hex : e * X ≤ η / 4 := by nlinarith
    have h17 : η / 4 ≤ 17 * η / Z ^ 2 :=
      hη4.trans (div_le_div_of_nonneg_right (by linarith) hZ2p.le)
    constructor <;> nlinarith
  · push Not at hg2
    have hg1 : 0 ≤ (1 - e) * X - k * Z := by linarith
    have hsum : Z / 2 ≤ ((1 - e) * X - k * Z) + (((k : ℝ) + 1) * Z - X) := by nlinarith
    -- the smaller of the two gaps is at most `16 η / Z^2`
    have hX2 : X ^ 2 ≤ 1 := by nlinarith
    by_cases h1 : Z / 4 ≤ (1 - e) * X - k * Z
    · refine ⟨k + 1, ?_⟩
      have hb : (((k : ℝ) + 1) * Z - X) * Z ^ 2 ≤ 16 * η := by
        have := mul_le_mul_of_nonneg_right h1 (le_of_lt hg2)
        nlinarith
      rw [abs_le]
      push_cast
      constructor
      · have : (((k : ℝ) + 1) * Z - X) ≤ 16 * η / Z ^ 2 := by
          rw [le_div_iff₀ hZ2p]; linarith
        have : 16 * η / Z ^ 2 ≤ 17 * η / Z ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) hZ2p.le
        linarith
      · have : 0 ≤ 17 * η / Z ^ 2 := by positivity
        linarith
    · push Not at h1
      refine ⟨k, ?_⟩
      have hg2' : Z / 4 ≤ ((k : ℝ) + 1) * Z - X := by linarith
      have hb : ((1 - e) * X - k * Z) * Z ^ 2 ≤ 16 * η := by
        have := mul_le_mul_of_nonneg_left hg2' hg1
        nlinarith
      have hb' : (1 - e) * X - k * Z ≤ 16 * η / Z ^ 2 := by
        rw [le_div_iff₀ hZ2p]; linarith
      have hex : e * X ≤ η / 4 := by nlinarith
      rw [abs_le]
      constructor
      · have : 0 ≤ 17 * η / Z ^ 2 := by positivity
        nlinarith
      · have e17 : 17 * η / Z ^ 2 = 16 * η / Z ^ 2 + η / Z ^ 2 := by ring
        rw [e17]
        nlinarith

/-- The last step of Lemma 3.4: from `|X - k'Z| ≤ 17η/Z^2` to the ratio bound, with `k' ≥ 1`. -/
theorem ratio_finish {X Z ζ η : ℝ} {k' : ℕ} (hζ : 0 < ζ) (hZ2 : 2 * ζ ≤ Z) (hZX : Z ≤ X)
    (hη : 0 ≤ η) (hηs : 17 * η < ζ ^ 3) (hk' : |X - k' * Z| ≤ 17 * η / Z ^ 2) :
    1 ≤ k' ∧ |X / Z - k'| ≤ 17 * η / ζ ^ 3 := by
  have hZ0 : 0 < Z := by linarith
  have hζ3 : 0 < ζ ^ 3 := by positivity
  have hZ3 : ζ ^ 3 ≤ Z ^ 3 := by
    have h1 : (2 * ζ) ^ 3 ≤ Z ^ 3 := pow_le_pow_left₀ (by linarith) hZ2 3
    have h2 : (2 * ζ) ^ 3 = 8 * ζ ^ 3 := by ring
    linarith
  have hbound : |X / Z - k'| ≤ 17 * η / ζ ^ 3 := by
    have e1 : X / Z - k' = (X - k' * Z) / Z := by field_simp
    rw [e1, abs_div, abs_of_pos hZ0, div_le_iff₀ hZ0]
    refine hk'.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hζ3]
    have h17 : 0 ≤ 17 * η := by positivity
    calc 17 * η * ζ ^ 3 ≤ 17 * η * Z ^ 3 := mul_le_mul_of_nonneg_left hZ3 h17
      _ = 17 * η * Z * Z ^ 2 := by ring
  refine ⟨?_, hbound⟩
  by_contra h0
  have hk0 : k' = 0 := by omega
  rw [hk0] at hbound
  simp only [Nat.cast_zero, sub_zero] at hbound
  rw [abs_of_pos (div_pos (by linarith) hZ0)] at hbound
  have : 1 ≤ X / Z := (one_le_div hZ0).mpr hZX
  have : 17 * η / ζ ^ 3 < 1 := (div_lt_one hζ3).mpr hηs
  linarith

/-- The witness inequality of `ratio_witness` in densities, with losses at most `η n`. -/
theorem witness_density {X Z e η N : ℝ} {k : ℕ} {ra rb ra' rb' : ℝ} (hN : 0 < N)
    (hZ0 : 0 ≤ Z) (hZX : Z ≤ X) (he0 : 0 ≤ e) (he1 : e ≤ 1) (hη : 0 ≤ η)
    (hra : ra = X * N) (hrb : rb = Z * N)
    (hla : ra - ra' ≤ η * N) (hlb : rb - rb' ≤ η * N)
    (hwit : ((1 - e) * ra - k * rb) * ((k + 1) * rb - ra) ≤
      ((k : ℝ) + 1) * ((1 - e) * ra * (rb - rb') + rb * (ra - ra'))) :
    ((1 - e) * X - k * Z) * ((k + 1) * Z - X) ≤ 2 * (k + 1) * X * η := by
  subst hra hrb
  have hk0 : (0 : ℝ) ≤ k + 1 := by positivity
  have hXn0 : 0 ≤ X * N := mul_nonneg (hZ0.trans hZX) hN.le
  have hq : (1 - e) * (X * N) ≤ X * N := by
    have := mul_nonneg he0 hXn0
    linarith [show (1 - e) * (X * N) = X * N - e * (X * N) by ring]
  have hXn : 0 ≤ (1 - e) * (X * N) := mul_nonneg (by linarith) hXn0
  have hb1 : (1 - e) * (X * N) * (Z * N - rb') ≤ X * N * (η * N) :=
    (mul_le_mul_of_nonneg_left hlb hXn).trans (mul_le_mul_of_nonneg_right hq (by positivity))
  have hb2 : Z * N * (X * N - ra') ≤ X * N * (η * N) :=
    (mul_le_mul_of_nonneg_left hla (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hZX hN.le) (by positivity))
  have hfin := hwit.trans (mul_le_mul_of_nonneg_left (add_le_add hb1 hb2) hk0)
  have e1 : ((1 - e) * (X * N) - k * (Z * N)) * ((k + 1) * (Z * N) - X * N) =
      ((1 - e) * X - k * Z) * ((k + 1) * Z - X) * N ^ 2 := by ring
  have e2 : ((k : ℝ) + 1) * (X * N * (η * N) + X * N * (η * N)) =
      2 * (k + 1) * X * η * N ^ 2 := by ring
  rw [e1, e2] at hfin
  exact le_of_mul_le_mul_right hfin (by positivity)

variable {ι : Type u} {n : ℕ}

/-- Loss of a word of least rank under a return within the flat budget. -/
theorem flat_loss {A : DFA ι (Fin n)} {s L : ℕ} {a u : List ι} (ha : A.rank a = A.minRank s)
    (hlen : (a ++ u).length ≤ L) :
    (A.rank a : ℝ) - A.rank (a ++ u) ≤ A.rankR s - A.rankR L := by
  have h1 : A.rankR L ≤ A.rank (a ++ u) := by
    unfold DFA.rankR; exact_mod_cast A.minRank_le hlen
  have h2 : (A.rank a : ℝ) = A.rankR s := by unfold DFA.rankR; rw [ha]
  linarith

/-- The integer ratio of two flat lengths, with `K = 17`. -/
theorem ratio_of_flat (ζ η₁ : ℝ) (hζ : 0 < ζ) (hζ4 : ζ ≤ 1 / 4) (hη : 0 < η₁)
    (hn : 2 ≤ n) (A : DFA ι (Fin n)) (hc : A.StronglyConnected)
    (J s t : ℕ) (hJ : 4 / η₁ ≤ (2 : ℝ) ^ J) (hst : s ≤ t)
    (hz : 2 * ζ * n ≤ A.rankR (4 * t + J * n ^ 2))
    (hfs : A.rankR s - A.rankR (4 * s + J * n ^ 2) ≤ η₁ * n)
    (hft : A.rankR t - A.rankR (4 * t + J * n ^ 2) ≤ η₁ * n) :
    ∃ k : ℕ, 1 ≤ k ∧ |A.rankR s / A.rankR t - k| ≤ 17 * η₁ / ζ ^ 3 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hrt : 0 < A.rankR t := A.rankR_pos t
  have hts : A.rankR t ≤ A.rankR s := A.rankR_antitone hst
  have hratio1 : 1 ≤ A.rankR s / A.rankR t := (one_le_div hrt).mpr hts
  -- the trivial case
  by_cases htriv : 1 ≤ 17 * η₁ / ζ ^ 3
  · refine ⟨⌊A.rankR s / A.rankR t⌋₊, Nat.le_floor (by exact_mod_cast hratio1), ?_⟩
    have h1 := Nat.floor_le (le_trans zero_le_one hratio1)
    have h2 := Nat.lt_floor_add_one (A.rankR s / A.rankR t)
    rw [abs_le]
    constructor <;> linarith
  push Not at htriv
  have hζ3 : 0 < ζ ^ 3 := by positivity
  have hηs : 17 * η₁ < ζ ^ 3 := by rwa [div_lt_one hζ3] at htriv
  have hζ3le : ζ ^ 3 ≤ ζ := by
    have : ζ ^ 2 ≤ 1 := by nlinarith
    nlinarith
  -- the two words
  obtain ⟨a, ha, hra⟩ := A.exists_minRank s
  obtain ⟨b, hb, hrb⟩ := A.exists_minRank t
  set X := A.rankR s / n with hX
  set Z := A.rankR t / n with hZ
  set e : ℝ := (1 / 2 : ℝ) ^ J with he
  have he0 : 0 ≤ e := by positivity
  have he1 : e ≤ η₁ / 4 := by
    have h2 : (0 : ℝ) < 2 ^ J := by positivity
    rw [he, one_div_pow, div_le_div_iff₀ h2 (by norm_num)]
    rw [div_le_iff₀ hη] at hJ
    linarith
  have hZ2 : 2 * ζ ≤ Z := by
    rw [hZ, le_div_iff₀ hn0]
    exact hz.trans (A.rankR_antitone (by omega))
  have hZ0 : 0 < Z := by linarith
  have hZX : Z ≤ X := div_le_div_of_nonneg_right hts hn0.le
  have hX1 : X ≤ 1 := by
    rw [hX, div_le_one hn0]
    simpa using A.rankR_le_card s
  have hηZ : η₁ ≤ Z / 2 := by nlinarith
  have hee : e ≤ 1 := by nlinarith
  -- the integer `k`: largest with `k Z ≤ (1 - e) X`
  have hqX : 0 ≤ (1 - e) * X := mul_nonneg (by linarith) (by linarith)
  set k := ⌊(1 - e) * X / Z⌋₊ with hk
  have hk1 : (k : ℝ) * Z ≤ (1 - e) * X := by
    have := Nat.floor_le (div_nonneg hqX hZ0.le)
    rw [← hk, le_div_iff₀ hZ0] at this
    exact this
  have hk2 : (1 - e) * X < (k + 1) * Z := by
    have := Nat.lt_floor_add_one ((1 - e) * X / Z)
    rw [← hk, div_lt_iff₀ hZ0] at this
    exact this
  have hra' : (A.rank a : ℝ) = X * n := by
    rw [hX, div_mul_cancel₀ _ hn0.ne']; unfold DFA.rankR; rw [hra]
  have hrb' : (A.rank b : ℝ) = Z * n := by
    rw [hZ, div_mul_cancel₀ _ hn0.ne']; unfold DFA.rankR; rw [hrb]
  -- the witness
  have hq0 : (0 : ℝ) ≤ 1 - (1 / 2) ^ J := by rw [← he]; linarith
  have hkr : (k : ℝ) * A.rank b ≤ (1 - (1 / 2) ^ J) * A.rank a := by
    rw [hra', hrb', ← he]
    have := mul_le_mul_of_nonneg_right hk1 hn0.le
    linarith [show (k : ℝ) * (Z * n) = k * Z * n by ring,
      show (1 - e) * (X * n) = (1 - e) * X * n by ring]
  obtain ⟨v, hv, hwit⟩ := (hc.block_comparison J).ratio_witness hq0 a b k hkr
  rw [← he] at hwit
  have hla := (flat_loss hra (u := v ++ a) (L := 4 * s + J * n ^ 2)
    (by simp only [List.length_append]; omega)).trans hfs
  have hlb := (flat_loss hrb (u := v ++ (a ++ b)) (L := 4 * t + J * n ^ 2)
    (by simp only [List.length_append]; omega)).trans hft
  have hwX := witness_density hn0 hZ0.le hZX he0 hee hη.le hra' hrb' hla hlb hwit
  obtain ⟨k', hk'⟩ := ratio_arith k hZ0 hZX hX1 he0 he1 hηZ hk1 hk2 hwX
  obtain ⟨hk'1, hbound⟩ := ratio_finish hζ hZ2 hZX hη.le hηs hk'
  have hrat : A.rankR s / A.rankR t = X / Z := by
    rw [hX, hZ]; field_simp
  exact ⟨k', hk'1, by rwa [hrat]⟩

end Cerny.Effective.C1
