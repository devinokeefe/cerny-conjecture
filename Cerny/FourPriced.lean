module

public import Cerny.FourCost

/-! # Ratio four. Simultaneous fans, dispersion and last-price bounds -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Finset Stat Rowan Diffuse
open scoped Classical

universe u

variable {n H M : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Y Z R T T' : Finset (Fin n)} {w v g t a D : List ι}
    {x y z q q' : Fin n} {U V : Draw ι} {c : ℝ}
    {S : Sequence.{u}} {p ρ α η : ℝ}

open Filter Real
open scoped Topology

theorem priced (P : CaseASequence S) (r : P.PreTwo) (h : r.j = 1) (hk : P.D.k = 4)
    (X : (i : ℕ) → Finset (Fin (S.n i)))
    (hx : Tendsto (fun i => ((X i).card:ℝ)/S.n i) atTop (𝓝 r.x))
    (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∀ᶠ i in atTop, ∀ ρ : ℝ, 0 ≤ ρ → ρ*(S.n i:ℝ)^4 ≤ 1 →
      ∃ M w p₀ b, Price (S.A i) (X i) ((S.A i).fullImage (r.first.a i)) (r.selector.D i)
        (powerBudget (S.n i) (2-η)) M ρ w p₀ b := by
  let α := P.D.z/2
  have hz := P.D.pos
  have ha : 0 < α := half_pos hz
  obtain ⟨M,hM⟩ := exists_nat_gt (1000/α)
  obtain ⟨_,β,_,hb,hrec⟩ := P.D.record
  obtain ⟨_,ξ,_,hξ,_,hf⟩ := Fan.eventually_fans.{u} ha hb
    (show 0 < 1-η by linarith only [hη'])
  rw [show 1+(1-η)=2-η by ring] at hf
  obtain ⟨Q,hq,hQ⟩ := exists_between (show
      max P.D.q (max (3-η) (3-r.selector.θ)) < 3 by
    exact max_lt P.D.right_lt (max_lt (sub_lt_self _ hη) (sub_lt_self _ r.selector.positive)))
  obtain ⟨h₀,h₁,h₂⟩ := (show P.D.q < Q ∧ 3-η < Q ∧ 3-r.selector.θ < Q by
    simpa only [max_lt_iff] using hq)
  obtain ⟨w,hw⟩ := S.exists_interior_price Q
  obtain ⟨hr,hl⟩ := P.D.last.interior_chart P.D.record
    (P.D.left_lt.trans P.D.ordered).le le_rfl h₀ hQ hw
  have hz' : r.x = 4 * P.D.z := by simpa [h,hk] using r.last
  have hx' : r.x < 401/100*P.D.z := by linarith only [hz',hz]
  have hz'' : 99/100*P.D.z < P.D.z := by linarith only [hz]
  have hrare := Kernel.pre_two_singletons P r h (α/1000) (by positivity)
  filter_upwards [hrec,S.grows.eventually hf,
    Pulse.eventually_power S hξ ((2*M+1:ℕ):ℝ),
    Pulse.eventually_power S (sub_pos.mpr h₁) 1000000,
    Pulse.eventually_power S (sub_pos.mpr h₂) (1/(α/32000)),
    Pulse.eventually_power S (show (0:ℝ)<3 by norm_num) 1000000,
    r.selector.length,hrare,
    hx.eventually (lt_mem_nhds r.positive),hx.eventually (gt_mem_nhds hx'),
    hr.eventually (lt_mem_nhds hz''),
    (hl Q h₀).eventually (gt_mem_nhds (show 0 < α/32000 by positivity))]
    with i hrec hf hsize hH hD hbig hlen hwid hx₀ hx₁ hr' hl'
  intro ρ hρ hρ'
  have hn := S.real_size_pos i
  have hr₀ : 99/100*P.D.z*S.n i < ((S.A i).rank (w i):ℝ) :=
    (lt_div_iff₀ hn).mp hr'
  have ha' : α*S.n i ≤ ((S.A i).rank (w i):ℝ) := by
    unfold α
    linarith only [hr₀,mul_pos hz hn]
  have hx₂ : ((X i).card:ℝ) < 401/100*P.D.z*S.n i := (div_lt_iff₀ hn).mp hx₁
  have hx₃ : 0 < ((X i).card:ℝ) := by simpa using (lt_div_iff₀ hn).mp hx₀
  have hb' : ((X i).card:ℝ) ≤ 41/10*(S.A i).rank (w i) := by
    linarith only [hx₂,hr₀,mul_pos hz hn]
  have hfee := fee (by simpa using hbig : 1000000 ≤ (S.n i:ℝ)^3)
    hρ hρ' (S.A i) (w i)
  obtain ⟨hm,hM'⟩ := cost_size (n:=S.n i) ha hM
  refine ⟨M,w i,_,_,assemble_price (hw i) (by positivity) hx₃ hb' ha' hm hM'
    hρ hfee (cost_horizon hn hH) (cost_length hn (le_of_lt hl'))
    (cost_length hn (cost_power hn (by positivity) hlen hD)) hwid ?_⟩
  intro hprot x y hne
  have hle : 2*M+1 ≤ Fan.size (S.n i) ξ :=
    (Nat.cast_le (α:=ℝ)).mp (hsize.trans (Fan.size_lower _ _))
  have hs := (hf (S.Letter i) (S.A i) ((S.A i).fullImage (w i))
    hrec.1 hrec.2.1 hrec.2.2.1 ha' hprot).2
  exact fan_shrink (hs x y hne) hle

end Cerny.Four
