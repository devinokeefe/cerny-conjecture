module

public import Cerny.RowanMarks
public import Cerny.RowanInformation

/-!
# Rowan (2)–(3). Length and duration of the actual reverse word

A stopped draw records the entire physical word together with the count
of the fresh blocks. The early-mark hypothesis implies a pathwise lower
bound on the stopping time and applies to trajectories of every length
up to the requested cutoff.
-/

@[expose] public section
noncomputable section

namespace Cerny.Rowan

open Stat Finset

variable {ι : Type*} {n : ℕ}
    (A : DFA ι (Fin n)) (p : Fin n → ℝ) (G : Draw ι) (B v : ℝ)

def evolve (i : G.Ω) (w : List ι) := G.word i ++ w
def marked (w : List ι) := (marks A p B v w).Nonempty

def finalWord (N : ℕ) (i : Path G.Ω N) :=
  (stop (evolve G) (marked A p B v) N [] i).2

def clock (N : ℕ) (i : Path G.Ω N) :=
  (stop (evolve G) (marked A p B v) N [] i).1

def time (N : ℕ) := duration G.law (evolve G) (marked A p B v) N []

def terminal (N : ℕ) (i : Path G.Ω N) :=
  A.pushRow (finalWord A p G B v N i) p

theorem clock_spec {N : ℕ} (i : Path G.Ω N) :
    clock A p G B v N i ≤ N ∧ (clock A p G B v N i < N →
      ∀ x, ¬Mark B v (terminal A p G B v N i) x) := by
  obtain ⟨hl, h⟩ := stop_spec (evolve G) (marked A p B v) N [] i
  exact ⟨hl, fun h₁ x hx => h h₁ ⟨x, mem_marks.mpr hx⟩⟩

theorem stop_length {C : ℕ} (h : ∀ i, (G.word i).length ≤ C)
    (active : List ι → Prop) (N : ℕ) (w : List ι) (i : Path G.Ω N) :
    (stop (evolve G) active N w i).2.length ≤
      w.length + C * (stop (evolve G) active N w i).1 := by
  induction N generalizing w with
  | zero => simp [stop]
  | succ N ih =>
    by_cases ha : active w
    · rw [stop_on (evolve G) active ha, Nat.mul_add, Nat.mul_one]
      dsimp only
      have hc := ih (evolve G i.1 w) i.2
      have he : (evolve G i.1 w).length = (G.word i.1).length + w.length :=
        List.length_append
      have hf := h i.1
      omega
    · rw [stop_off (evolve G) active ha]
      simp

theorem final_length {C : ℕ} (h : ∀ i, (G.word i).length ≤ C)
    {N : ℕ} (i : Path G.Ω N) :
    (finalWord A p G B v N i).length ≤ C * clock A p G B v N i := by
  simpa only [finalWord, clock, List.length_nil, Nat.zero_add]
    using stop_length G h (marked A p B v) N [] i

theorem time_early {C T N : ℕ} (h : ∀ i, (G.word i).length ≤ C)
    (ht : T ≤ N)
    (hm : ∀ w : List ι, w.length ≤ C*T → ∃ y, Mark B v (A.pushRow w p) y) :
    (T : ℝ) ≤ time A p G B v N := by
  apply (iid G.law N).le_mean
  intro i
  apply Nat.cast_le.mpr
  by_contra! ha
  change clock A p G B v N i < T at ha
  obtain ⟨y, hy⟩ := hm _ ((final_length A p G B v h i).trans (Nat.mul_le_mul_left C ha.le))
  exact (clock_spec A p G B v i).2 (ha.trans_le ht) y hy

theorem time_upper (N : ℕ) : time A p G B v N ≤ N := duration_le _ _ _ _ _

theorem time_nonneg (N : ℕ) : 0 ≤ time A p G B v N :=
  (iid G.law N).mean_nonneg (fun _ => Nat.cast_nonneg _)

theorem clock_mean (N : ℕ) :
    (iid G.law N).mean (fun i => (clock A p G B v N i : ℝ)) = time A p G B v N := rfl

/-- The expected cost of overflow is linear in the later stopping time. -/
theorem stopped_excess {C : ℕ} (h : ∀ i, (G.word i).length ≤ C)
    {b price ρ : ℝ} (hb : b ≤ B) (hp : 0 ≤ price)
    (he : Excess A p C b price ρ) (N : ℕ) :
    (iid G.law N).mean (fun i => ∑ x, over B (terminal A p G B v N i x)) ≤
      price * (C * (1 + time A p G B v N) : ℝ) + ρ := by
  have hi (i : Path G.Ω N) :
      (∑ x, over B (terminal A p G B v N i x)) ≤
        price * (C * (clock A p G B v N i : ℝ) + C) + ρ := by
    have hl : ((finalWord A p G B v N i).length : ℝ) ≤ C * (clock A p G B v N i : ℝ) :=
      by exact_mod_cast final_length A p G B v h i
    apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hl le_rfl) hp) le_rfl)
    apply le_trans _ (he (finalWord A p G B v N i))
    exact sum_le_sum fun _ _ => max_le_max (sub_le_sub le_rfl hb) le_rfl
  apply ((iid G.law N).mean_mono hi).trans_eq
  simp only [FiniteLaw.mean_add, FiniteLaw.mean_const, FiniteLaw.mul_mean, clock_mean]
  ring

end Cerny.Rowan
