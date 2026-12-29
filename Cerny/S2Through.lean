module

public import Cerny.S2Full

/-!
# S2. Reading a list against the terminal physical price

The physical endpoint here is the minimum at a fixed multiplier.
Its word may have any subcubic length. No identification with the
last open plateau is made.
-/

@[expose] public section

noncomputable section

namespace Cerny.Stat.Window

open Cerny.Chart Cerny.Scale

universe u

variable {n : ℕ} {ι : Type u} {A : DFA ι (Fin n)} {α δ : ℝ} (w : Window A α δ)
    {s : List ι} {p : ℝ}

/-- S2.36. Start from the fixed-price endpoint, insert one fresh mixer
and the desired command, and read the same terminal word again. -/
theorem terminal_read (hs : A.PriceMinimizer p s) (hp : 0 ≤ p) (v : List ι) :
    let μ := referenceRow A w.B w.p w.W
    let q := (A.rank s : ℝ) / A.rank w.B
    (∑ x, |q * A.pushRow (v ++ s) μ x - setRow (A.fullImage s) x|) ≤
      1 + 2 * (p * (↑(w.b + v.length + s.length) : ℝ)) := by
  intro μ q
  let R := A.fullImage s
  let e := FiniteLaw.point ()
  let T := fun _ : Unit => R
  let G := fun i => (w.W i ++ w.B) ++ (v ++ s)
  have hsub (j : Unit) (k : w.Ω) : A.act (T j) (G k) ⊆ R := by
    unfold G
    rw [DFA.act_append, DFA.act_append _ _ v s]
    exact A.act_subset_fullImage _ _
  have h := mean_calibration (t := e) (T := T)
    ((w.f.mixer.suffix w.B).suffix (v ++ s))
    (A.fullImage w.B) (A.fullImage_nonempty w.B) R hsub
  have hn : 1 ≤ (n : ℝ) := by
    exact_mod_cast (show 0 < n by simpa only [Fintype.card_fin] using A.card_pos)
  have ht := mass_tiny e T hn
  have hr : mass e T = R.card := e.mean_const _
  have hm : (R.card : ℝ) -
      mass (e.prod w.p) (fun i => A.act (T i.1) (G i.2)) ≤
        p * (↑(w.b + v.length + s.length) : ℝ) := by
    rw [mass, ← (e.prod w.p).mean_const (R.card : ℝ), ← FiniteLaw.mean_sub]
    apply FiniteLaw.mean_le
    intro i
    have hlen : (G i.2).length ≤ w.b + v.length + s.length := by
      unfold G
      simp only [List.length_append]
      have := w.f.cost i.2
      omega
    have ht' := (hs.loss_append (G i.2)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen) hp)
    rw [DFA.rank, DFA.rank, DFA.fullImage_append] at ht'
    exact ht'
  rw [hr] at ht h
  unfold μ referenceRow
  rw [push_meanCounts]
  apply h.trans
  change (R.card : ℝ) * _ + (R.card + R.card -
      2 * mass (e.prod w.p) (fun i => A.act (T i.1) (G i.2))) ≤ _
  linarith only [hm, ht]

end Cerny.Stat.Window
