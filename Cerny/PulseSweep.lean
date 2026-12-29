module

public import Cerny.PulseStep

/-!
# G, marker rank (13). A complete pulse

The underlying coloring is held fixed throughout the sweep. The
comparison word chosen at each step can depend on all earlier steps.
-/

@[expose] public section

namespace Cerny.Pulse

open Finset

variable {ι κ : Type*} [DecidableEq κ] {n H d : ℕ} {A : DFA ι (Fin n)}
    {B u : List ι}

def IsReturn (B w : List ι) : Prop := w = [] ∨ ∃ v, w = v ++ B

theorem IsReturn.prepend {T : List ι} (h : IsReturn B T) (u v : List ι) :
    IsReturn B (((u++B)++(v++B))++T) := by
  right
  rcases h with rfl | ⟨t,rfl⟩
  · exact ⟨(u++B)++v, by simp⟩
  · exact ⟨((u++B)++(v++B))++t, by simp⟩

theorem Setup.sweep (q : Setup A B u H d) (f : Fin n → κ)
    (hsmall : 16 * (small (A.fullImage B) f (8*d)).card ≤ A.rank B)
    (j : ℕ) (hj : 400 * (j*d) ≤ A.rank B) :
    ∃ T : List ι, IsReturn B T ∧ T.length ≤ j*(4*H) ∧
      A.act (A.fullImage B) T ⊆ A.fullImage B ∧
      j*d ≤ 2 * cuts (A.fullImage B) f (A.act (A.fullImage B) T) ∧
      (A.fullImage B \ A.act (A.fullImage B) T).card ≤ 2*(j*d) := by
  induction j with
  | zero =>
    refine ⟨[], Or.inl rfl, ?_⟩
    simp
  | succ j ih =>
    rw [Nat.succ_mul j d] at hj
    obtain ⟨T, hr, hl, ht, hc, hm⟩ := ih (by omega)
    obtain ⟨v,hv,hret,hgain,hsize⟩ := q.step f hsmall ht (by omega)
    refine ⟨_, hr.prepend u v, ?_, hret, ?_, ?_⟩
    · have hfirst := q.short
      have hroom := q.room
      simp only [List.length_append, Nat.succ_mul j] at hfirst ⊢
      omega
    · rw [Nat.succ_mul j d]
      omega
    · rw [Nat.succ_mul j d]
      omega

theorem Setup.split (q : Setup A B u H d) (f : Fin n → κ)
    (hsmall : 16 * (small (A.fullImage B) f (8*d)).card ≤ A.rank B)
    {X : Finset (Fin n)} (hX : X ⊆ A.fullImage B)
    (hclose : 3200 * (A.fullImage B \ X).card ≤ A.rank B) :
    ∃ T : List ι, IsReturn B T ∧ d*T.length ≤ A.rank B * H ∧
      A.rank B ≤ 3200 * cuts (A.fullImage B) f (A.act X T) := by
  let j := A.rank B / (400*d)
  have hprod : 400*d*j = 400*(j*d) := by ring
  have hd := Nat.mod_lt (A.rank B) (show 0 < 400*d from Nat.mul_pos (by decide) q.positive)
  have hj := Nat.mod_add_div (A.rank B) (400*d)
  change _ + (400*d)*j = A.rank B at hj
  rw [hprod] at hj
  have he : 400 * (j*d) ≤ A.rank B := by omega
  have hl : A.rank B < 400*(j*d)+400*d := by omega
  obtain ⟨T, hr, ht, hh, hg, _⟩ := q.sweep f hsmall j he
  refine ⟨T, hr, ?_, ?_⟩
  · calc
      _ ≤ d * (j * (4*H)) := Nat.mul_le_mul_left _ ht
      _ = (4 * (j*d)) * H := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have hs := q.sparse
    have ha := cuts_loss f hh (A.act_mono hX T)
    have hb := lost_card A (A.fullImage B) X T
    omega

end Cerny.Pulse
