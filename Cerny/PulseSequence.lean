module

public import Cerny.PulseSequenceFreq
public import Cerny.PulseSequenceRepeat

/-!
# Marker amplification (8), (10). The finite sequential growth argument

One deterministic prefix is retained throughout. At each step the next
suffix is chosen after the current list and section. A large cluster
appears at some step because the initial logarithmic potential cannot
pay for J successive large disagreements.
-/

@[expose] public section
noncomputable section

namespace Cerny.Pulse

open Stat Finset Real Sequential
open scoped Classical

variable {ι : Type*} {n J K B D T : ℕ} {A : DFA ι (Fin n)}
    {X H : Finset (Fin n)} {L : Finset (List ι)}
    {b q : List ι} {Q R : Draw ι} {r E δ : ℝ}

namespace Sequential

theorem from_near
    (hfreq : ∀ x ∈ H, δ ≤ Marker.freq A (A.fullImage b) Q (A.evalFrom x q) (A.evalFrom x q))
    (hinj : Set.InjOn (fun x => A.evalFrom x q) ↑H)
    {x : Fin n} (h : K ≤ 8*(near (A.fullImage b) H (separation A X L R b q) r x).card) :
    ∃ U : Finset (Fin n), (K:ℝ)/8 ≤ U.card ∧
      (∀ y ∈ U, δ ≤ Marker.freq A (A.fullImage b) Q y y) ∧
      ∀ y ∈ U, ∀ z ∈ U, Marker.dist A (pattern A X L) R b y z ≤ 2*r := by
  let F := near (A.fullImage b) H (separation A X L R b q) r x
  have hf : F ⊆ H := (filter_subset _ _).trans inter_subset_right
  refine ⟨A.act F q,?_,?_,?_⟩
  · rw [(A.card_act_eq_iff F q).mpr (hinj.mono hf)]
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<8), mul_comm]
    exact_mod_cast h
  · intro y hy
    obtain ⟨a,ha,rfl⟩ := A.mem_act.mp hy
    exact hfreq a (hf ha)
  intro y hy z hz
  obtain ⟨a,ha,rfl⟩ := A.mem_act.mp hy
  obtain ⟨a',ha',rfl⟩ := A.mem_act.mp hz
  have h₁ := (mem_filter.mp ha).2
  have h₂ := (mem_filter.mp ha').2
  let C := fun y j => pattern A X L (A.evalFrom (A.evalFrom y q) (R.word j ++ b))
  let E := fun y j => C x j ≠ C y j
  rw [two_mul]
  refine le_trans ?_ ((R.law.prob_or_le (E a) (E a')).trans (add_le_add h₁ h₂))
  apply R.law.prob_mono
  intro j h
  by_cases he : C x j = C a j
  · exact Or.inr fun h' => h (he.symm.trans h')
  exact Or.inl he

theorem cannot_pay {m : ℕ} (hn : 1 < n) (hm : 0 < m) (hmn : m ≤ n)
    (hJ : 0 < J) :
    (m:ℝ) * log m < J * ((m:ℝ)*(16*log n/J)/4) := by
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hn' : 1 < (n:ℝ) := by exact_mod_cast hn
  have hlog := mul_le_mul_of_nonneg_left
    (log_le_log hm' (Nat.cast_le.mpr hmn)) hm'.le
  have hJ' : (J:ℝ) ≠ 0 := (Nat.cast_pos.mpr hJ).ne'
  have he : J * ((m:ℝ)*(16*log n/J)/4) = 4 * m * log n := by
    field_simp
    ring
  linarith only [he,hlog,mul_pos hm' (log_pos hn')]

end Sequential

theorem sequence (hn : 1 < n) (hj : 0 < J) (hδ : 0 ≤ δ)
    (he : 16*(E+2*((J:ℝ)+1)*D+δ*n) ≤ A.rank b)
    (hb : b.length ≤ B) (hQ : ∀ i, (Q.word i).length ≤ B)
    (hR : ∀ i, (R.word i).length ≤ B)
    (hd : ∀ v : List ι, v.length ≤ 2*B →
      A.rank b - (A.act (A.fullImage b) (v++b)).card ≤ D)
    (hX : X ⊆ A.fullImage b) (hL : ∀ v ∈ L, IsReturn b v ∧ v.length ≤ T)
    (hsmall : ∀ M : Finset (List ι), M.card ≤ (J+1)*L.card →
      (∀ v ∈ M, IsReturn b v ∧ v.length ≤ T+3*J*B) →
      ((sites A b X M K).card:ℝ) ≤ E) :
    ∃ U : Finset (Fin n), (K:ℝ)/8 ≤ U.card ∧
      (∀ x ∈ U, δ ≤ Marker.freq A (A.fullImage b) Q x x) ∧
      ∀ x ∈ U, ∀ y ∈ U, Marker.dist A (pattern A X L) R b x y ≤ 32 * log n / J := by
  obtain ⟨q,hq,H,_,hH,hinj,hf⟩ := fixed_prefix A (A.fullImage b) Q hδ hQ hd
  let r := 16 * log n / J
  have hr : 0 ≤ r := div_nonneg (mul_nonneg (by norm_num) (log_nonneg
    (by exact_mod_cast hn.le))) (Nat.cast_nonneg _)
  by_cases hx : ∃ x, K ≤ 8*(near (A.fullImage b) H (separation A X L R b q) r x).card
  · obtain ⟨x,hx⟩ := hx
    rw [show 32 * log n / J = 2*r by unfold r; ring]
    exact from_near hf hinj hx
  have hnear : ∀ x, 8*(near (A.fullImage b) H (separation A X L R b q) r x).card < K :=
    fun x => lt_of_not_ge fun h => hx ⟨x,h⟩
  obtain ⟨M,_,_,Z,_,_,hpay⟩ :=
    repeat_steps hX hr hq hR hb hd hL hsmall hH he hnear J le_rfl
  have hm := (A.rank_le_card b).trans_eq (Fintype.card_fin _)
  have hlt := cannot_pay hn (A.rank_pos b) hm hj
  exact False.elim (hlt.not_ge ((le_add_of_nonneg_left
    (volume_nonneg Z (pattern A X M))).trans hpay))

end Cerny.Pulse
