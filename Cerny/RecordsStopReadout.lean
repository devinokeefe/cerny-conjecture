module

public import Cerny.RecordsStopInput
public import Cerny.RecordsStopLive
public import Cerny.RecordsStopFar

/-!
# Stopped product. Uniformly many live readings after all short prefixes

The last-price word enters the coverage bound, but is absent from the
loss estimate for an individual test.
-/

@[expose] public section

noncomputable section

namespace Cerny.Rowan

open Stat Chart

universe u

variable {n B d : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {Y U V T : Finset (Fin n)} {G F : Draw ι} {ρ : ℝ}

variable {k K L C : ℕ} {b p₀ ε α : ℝ} {w u : List ι}

def Margin (n B L k K : ℕ) (α p₀ ε : ℝ) (w : List ι) (r : ℕ) : Prop :=
  let E := 4 * (p₀ * w.length + p₀ * B + ε)
  α * n + n / (K:ℝ) + E / radius k + E + p₀ * (L + (B : ℝ)) ≤ r

def Recovery (A : DFA ι (Fin n)) (Y V : Finset (Fin n)) (K : ℕ) : Prop :=
  ∀ t : List ι, ∀ y ∈ A.fullImage t, (A.wordFibre t y).card ≤ K →
    ∀ r : Fin n → ℝ, (∀ v : List ι, A.pushRow (v ++ t) r y = 0) →
    ∀ a : List ι, A.fullImage a ⊆ Y → ∀ x ∈ Y, x ∉ V → A.pushRow a r x = 0

theorem Minimizes.live_count {p : Fin n → ℝ}
    (z : Minimizes A (radius k) p₀ p u)
    (hK : 0 < K) (hk : 1 ≤ k) (hp : 0 ≤ p₀) (hε : 0 ≤ ε)
    (hn : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = A.rank w) (he : Excess A p B 1 p₀ ε)
    (hrank : ∀ v : List ι, (A.rank w : ℝ) - A.rank v ≤ p₀ * v.length)
    (hsmall : Margin n B L k K α p₀ ε w (A.rank w))
    (hcost : ∀ i, (G.word i).length ≤ B) :
    ∀ h : List ι, h.length ≤ L → ∀ i,
      α * n ≤ ((live A (Cerny.Rowan.retained A p u (radius k)) (h ++ G.word i ++ u) K).card : ℝ) := by
  intro h hh i
  have hd := radius_pos hk
  have hl := z.bounds hd.le (radius_le hk) hn hm he hrank
  have ht := coverage A p hd hK (A.fullImage_append_subset (h ++ G.word i) u)
  have hc := hrank (h ++ G.word i ++ u)
  have hlen : (h.length : ℝ) + (G.word i).length ≤ L + (B : ℝ) :=
    add_le_add (Nat.cast_le.mpr hh) (Nat.cast_le.mpr (hcost i))
  rw [List.length_append, List.length_append, Nat.cast_add, Nat.cast_add] at hc
  have hm' := mul_le_mul_of_nonneg_left hlen hp
  have hm'' := div_le_div_of_nonneg_right hl.2 hd.le
  have hbe : 0 ≤ p₀ * B + ε := by positivity
  unfold Margin at hsmall
  linarith only [hsmall, hc, hm', hm'', ht, hl.1, hbe]

theorem Excess.increase {p : Fin n → ℝ} {p₁ : ℝ} (h : Excess A p C b p₀ ρ)
    (hh : p₀ ≤ p₁) (he : ρ ≤ ε) :
    Excess A p C b p₁ ε := by
  intro v
  exact (h v).trans (add_le_add (mul_le_mul_of_nonneg_right hh (by positivity)) he)

theorem Route.readout (g : Route A Y G B d ρ)
    (hK : 0 < K) (hk : 1 ≤ k) (hp : 0 ≤ p₀) (hα : 0 < α)
    (hb : b = (Y.card : ℝ) / A.rank w) (hr : |b - (k : ℝ)| ≤ 1 / 10)
    (hprice : ∀ v : List ι, (A.rank w : ℝ) - (A.act (A.fullImage w) v).card ≤ p₀ * v.length)
    (hsmall : Margin n B L k K α p₀ (n * ρ) w (A.rank w))
    (hs : ∀ j, (F.word j).length + B ≤ C)
    (he : Excess A (row A Y (G.append F)) C b (b * p₀) (Y.card * ρ))
    (hrec : Recovery A Y V K) :
    ∃ u T, Readout A Y V (row A Y (G.append F)) G u T C L k K α b ((1+b)*p₀)
      (n * ρ) (32 * k) := by
  have hY := g.positive
  have hw : 0 < (A.rank w : ℝ) := Nat.cast_pos.mpr (A.rank_pos w)
  have hb' : 0 < b := hb.symm ▸ div_pos hY hw
  have hscale : b⁻¹ * (Y.card : ℝ) = A.rank w := by rw [hb]; field_simp
  have hε : b⁻¹ * Y.card * ρ ≤ n * ρ := by
    rw [hscale]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((A.rank_le_card w).trans_eq (Fintype.card_fin n))) g.nonneg
  have hε' : 0 ≤ n * ρ := mul_nonneg (Nat.cast_nonneg _) g.nonneg
  have hp₁ : p₀ ≤ (1+b)*p₀ := le_mul_of_one_le_left hp (le_add_of_nonneg_right hb'.le)
  let p := b⁻¹ • row A Y G
  have hn (x : Fin n) : 0 ≤ p x := mul_nonneg (inv_nonneg.mpr hb'.le) (row_nonneg ..)
  have hm : ∑ x, p x = A.rank w := by
    simp only [p, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, row_mass, hscale]
  have he' : Excess A p B 1 p₀ (n * ρ) := by
    have ha := excess_scaled g.nonempty (A.fullImage_nonempty w) g.mix g.room
      (inv_nonneg.mpr hb'.le) zero_le_one (hscale.trans (one_mul _).symm) hp hprice
    rw [one_mul] at ha
    exact ha.increase le_rfl hε
  have hrank (v : List ι) : (A.rank w : ℝ) - A.rank v ≤ p₀ * v.length :=
    (sub_le_sub_left (Nat.cast_le.mpr (Finset.card_le_card (A.act_subset_fullImage _ v)))
      _).trans (hprice v)
  obtain ⟨u, z⟩ := exists_min A (radius k) hp p
  let T := retained A p u (radius k)
  have ht (x : Fin n) (hx : x ∈ T) : |A.pushRow u p x - 1| ≤ radius k :=
    (Finset.mem_filter.mp hx).2
  refine ⟨u, T, hα, hk, hr, hp.trans hp₁, hε', ?_, ?_, ?_,
    z.live_count hK hk hp hε' hn hm he' hrank hsmall g.room, hrec⟩
  · have hh : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith only [hh]
  · apply he.increase
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp
    · exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))) g.nonneg
  · exact Minimizes.tested hk z g.nonempty g.mix hb' g.room hp ht hs hp₁ hε hε'

end Cerny.Rowan
