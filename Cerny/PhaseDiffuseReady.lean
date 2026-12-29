module

public import Cerny.PhaseDiffusePrune

/-!
# G17. Finite assembly of the diffuse-row law

H is a first-interval horizon for single returns and b bounds the
total prefix length exponent after the entropy updates.
-/

@[expose] public section
noncomputable section

namespace Cerny.Diffuse

open Finset Stat

def deletions (J D : ℕ) := J*(2*D) + 2*D
def travel (n k : ℕ) (a : ℝ) := 4 * a * (k:ℝ)^2 * n

structure Checks (n k H D L J N B : ℕ) (t a r ρ δ b : ℝ) : Prop where
  large : 2 ≤ n
  positive : 1 ≤ k
  room : k ≤ L
  tpos : 0 < t
  apos : 0 ≤ a
  cap : 0 < r
  cap_le : r ≤ 1
  duration : H ≤ powerBudget n b
  steps : J * H ≤ powerBudget n b
  defect : D ≤ powerBudget n (1-δ)
  long : Real.log n + 1 < (J:ℝ) * a^2
  enough : (n:ℝ)^2 * Real.exp (-(N:ℝ) * (t / (n*r))) ≤ 1/2
  corrections : (N:ℝ) * (travel n k a / (n*r)) < (B:ℝ)/2
  size : 0 < B
  covers : D ≤ B
  tube : (n:ℝ) * (ρ + r + 2 * (D + travel n k a / t) / B) + 2 * D +
    2 * ((k:ℝ)^2 * deletions J D) / t ≤ (n:ℝ)^(1-δ)
  remove : (k:ℝ) * deletions J D ≤ (n:ℝ)^(1-δ)
  thick : 2 * (n:ℝ)^δ ≤ L
  tight : 8*t + 2*t ≤ (n:ℝ)^(-δ)

variable {n k H D L J N B U Q : ℕ} {ι : Type*} {A : DFA ι (Fin n)}
    {Y Z : Finset (Fin n)} {w u : List ι}
    {t a r ρ δ b S : ℝ} {F G : Draw ι} {C : F.Ω × G.Ω → Finset (Fin n)}

theorem Frame.miss (h : Frame A Y u Z k F G C Q) (i : Input A Y u Z k S) :
    (F.law.prod G.law).mean (fun i => (↑(Y.card - k * (C i).card) : ℝ)) ≤ S + (k:ℝ)*Q := by
  apply FiniteLaw.mean_le
  intro j
  have hn := Nat.mul_le_mul_left k (h.lost j)
  rw [Nat.mul_sub] at hn
  have hh : Y.card - k * (C j).card ≤ Y.card - k * Z.card + k * Q := by omega
  apply (Nat.cast_le (α := ℝ) |>.mpr hh).trans
  rw [Nat.cast_add, Nat.cast_mul]
  exact add_le_add i.miss le_rfl

theorem Checks.law (c : Checks n k H D L J N B t a r ρ δ b)
    (g : Rowan.Route A (A.fullImage w) G H D ρ)
    (hρ : ρ ≤ (n:ℝ)^(-12:ℝ))
    (ht : Rowan.thinOn A (A.fullImage w) G L r)
    (hl : ∀ v : List ι, v.length ≤ H →
      (A.fullImage w).card - (A.act (A.fullImage w) v).card ≤ D)
    (hu : U + w.length ≤ H)
    (hg : (5*N + 3*(5*B) : ℕ) * Real.log n < Real.log (A.orderedReturns w U).card) :
    Law A (A.fullImage w) G k δ δ b := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast one_le_two.trans c.large
  have hthin : Rowan.thinOn A (A.fullImage w) G k r :=
    fun x hx y hy W hw => ht _ hx _ hy W (fun i => (hw i).trans c.room)
  refine ⟨⟨g.nonempty, g.returns, fun i => (g.room i).trans c.duration,
    fun i => (g.loss i).trans c.defect, g.mix.mono hρ⟩, ?_⟩
  intro u Z S i
  obtain ⟨M, s, e⟩ := approximate i g hthin c.cap.le c.cap_le c.apos hn c.positive c.long H
  have code : Coding M r t (travel n k a) N B :=
    ⟨lt_of_lt_of_le (by decide) c.large, c.cap, s.nonneg, s.peak, c.enough, c.corrections⟩
  have p := nearby c.large code e c.covers hu hl hg
  have he : 0 ≤ travel n k a := by have := c.apos; unfold travel; positivity
  have hs := many_large p e g ht c.tpos c.size he c.cap.le
  obtain ⟨X, hx, cl, hclass, hm⟩ := large_groups (A.fullImage w) M L c.tpos.le
  obtain ⟨F, C, f, hf, hle⟩ := s.realize
  obtain ⟨W, hw, hc, hlen, hrow⟩ := restore hclass c.tpos hle
  refine ⟨F,C,W,cl, fun j => (hf j).trans c.steps, f.sub, f.size,
    (f.miss i).trans (add_le_add le_rfl c.remove), hw.trans hx, ?_, ?_, ?_⟩
  · have hb : ((X \ W).card : ℝ) ≤ 2 * ((k:ℝ)^2 * deletions J D) / t :=
      (le_div_iff₀ c.tpos).mpr (hc.trans (mul_le_mul_of_nonneg_left
        (f.gap s.total) (by norm_num)))
    have hh : ((A.fullImage w \ W).card : ℝ) =
        ((A.fullImage w \ X).card : ℝ) + ((X \ W).card : ℝ) := by
      rw [card_sdiff_of_subset (hw.trans hx), card_sdiff_of_subset hx, card_sdiff_of_subset hw]
      have ha := card_le_card hx
      have hb := card_le_card hw
      exact_mod_cast (by omega : (A.fullImage w).card - W.card =
        (A.fullImage w).card - X.card + (X.card - W.card))
    rw [hh]
    exact (add_le_add ((Nat.cast_le.mpr (card_le_card hm)).trans hs) hb).trans c.tube
  · intro x h
    have ht := c.thick.trans (Nat.cast_le.mpr (hlen x h))
    rw [Nat.cast_mul, Nat.cast_ofNat] at ht
    exact le_of_mul_le_mul_left ht (by norm_num : (0:ℝ) < 2)
  intro x h y h' he
  exact (hrow x h y h' he).trans c.tight

end Cerny.Diffuse
