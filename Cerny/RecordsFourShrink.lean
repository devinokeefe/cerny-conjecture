module

public import Cerny.RecordsFourPull
public import Cerny.RecordsFourLocal

/-!
# The fixed suffix for median rank

From the current exceptional set choose one right shift that
shrinks its image outside the doubled-price optimizer. Restricting
to the kernel on the optimizer costs only the localized rank.
-/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Module Rowan Stat

variable {n t B d : ℕ} {ι R : Type*} [Field R]
    {A : DFA ι (Fin n)} {G : Draw ι} {X C F S T Z : Finset (Fin n)}
    {W U : Submodule R (Fin n → R)} {τ ρ a : ℝ} {w : List ι}

theorem push_map_append (W : Submodule R (Fin n → R)) (A : DFA ι (Fin n)) (v w : List ι) :
    W.map (push R A (v ++ w)) = (W.map (push R A v)).map (push R A w) := by
  ext b
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨_,⟨a,ha,rfl⟩,(push_append v w a).symm⟩
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    exact ⟨a,ha,push_append v w a⟩

theorem ChartStable.maps (h : ChartStable A X W) (hu : U ≤ W) (hr : A.act X w ⊆ X) :
    U.map (push R A w) ≤ W := by
  rintro _ ⟨b,hb,rfl⟩
  exact h w hr b (hu hb)

theorem mapped_support (hu : carrier U ⊆ Z) (hz : Z ⊆ X) (hr : A.act X w ⊆ X)
    (F : Finset (Fin n)) :
    carrier (spaceOn (U.map (push R A w)) Fᶜ) ⊆ A.act (A.hits Z w (X\F)) w := by
  intro y hy
  have hv := (carrier_mono (spaceOn_le ..)) hy
  obtain ⟨x,hx,rfl⟩ := A.mem_act.mp (carrier_map U w hv)
  have hf : A.evalFrom x w ∉ F := by
    obtain ⟨b,hb,hbx⟩ := mem_carrier.mp hy
    exact mem_compl.mp ((mem_spaceOn.mp hb).2 (mem_supp.mpr hbx))
  exact A.mem_act.mpr ⟨x,A.mem_hits.mpr ⟨hu hx,
    mem_sdiff.mpr ⟨hr (A.mem_act.mpr ⟨x,hz (hu hx),rfl⟩),hf⟩⟩,rfl⟩

theorem Median.trim (m : Median W X C F τ)
    (g : Route A X G B d ρ) (hs : ChartStable A X W)
    (ha : 0 ≤ a) (hu : ρ + (2*d + ((X\F).card:ℝ))/X.card ≤ a)
    (t : ℕ) (Z : Finset (Fin n)) (hz : Z ⊆ X\F)
    (ht : a^t * Z.card < 1) :
    ∃ w, Short A X (t*B) (t*d) w ∧
      ∀ U ≤ W, carrier U ⊆ Z →
        (finrank R (U.map (push R A w)):ℝ) ≤ t*(2*τ*(X\F).card) := by
  induction t generalizing Z with
  | zero =>
    refine ⟨[],short_nil,fun U _ hU => ?_⟩
    have he : Z = ∅ := by
      rw [pow_zero,one_mul] at ht
      exact card_eq_zero.mp (Nat.lt_one_iff.mp (by exact_mod_cast ht))
    have h₀ : U = ⊥ := by
      apply bot_unique
      intro b hb
      change b = 0
      funext x
      exact supp_sub.mp ((supp_carrier hb).trans hU) x (by simp [he])
    simp [h₀]
  | succ t ih =>
    obtain ⟨i,hi⟩ := G.law.exists_le_mean (fun j => ((A.hits Z (G.word j) (X\F)).card:ℝ))
    let v := G.word i
    let T := A.act (A.hits Z v (X\F)) v
    have hT : T ⊆ X\F := by
      intro z hz'
      obtain ⟨x,hx,rfl⟩ := A.mem_act.mp hz'
      exact (A.mem_hits.mp hx).2
    have hsmall : (T.card:ℝ) ≤ Z.card*a := by
      apply (Nat.cast_le.mpr (A.card_act_le _ v)).trans
      exact (hi.trans (g.hits Z (X\F))).trans
        (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
    have ht' : a^t * T.card < 1 := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsmall (by positivity)) _
      rwa [mul_comm (Z.card:ℝ), ← mul_assoc, ← pow_succ]
    obtain ⟨w,hw,h⟩ := ih T hT ht'
    have hv : A.act X v ⊆ X := g.returns i
    refine ⟨v++w,?_,?_⟩
    · obtain ⟨hw₁,hw₂,hw₃⟩ := hw
      unfold Short
      rw [List.length_append,DFA.act_append,Nat.succ_mul,Nat.succ_mul]
      have hl : v.length ≤ B := g.room i
      have h₁ : X.card - (A.act X v).card ≤ d := g.loss i
      have h₂ := (A.loss_subset hv w).trans hw₃
      exact ⟨by omega,(A.act_mono hv w).trans hw₂,by omega⟩
    intro U hU hZ
    let V := U.map (push R A v)
    have hV : V ≤ W := hs.maps hU hv
    have hcut := h (spaceOn V Fᶜ) ((spaceOn_le ..).trans hV)
      (mapped_support hZ (hz.trans sdiff_subset) hv F)
    have hV' : carrier V ⊆ A.act (X\F) v :=
      (carrier_map U v).trans (A.act_mono (hZ.trans hz) v)
    have hp := (m.projection hV hV').trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (A.card_act_le _ _)) (mul_nonneg (by norm_num) m.positive.le))
    rw [push_map_append,Nat.cast_succ,add_mul,one_mul,add_comm ((t:ℝ)*_)]
    apply (Nat.cast_le.mpr (project_then_map V F (push R A w))).trans
    rw [Nat.cast_add]
    exact add_le_add hp hcut

end Cerny.Four

