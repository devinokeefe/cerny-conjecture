module

public import Cerny.RecordsFourInput
public import Cerny.KernelSpace
public import Cerny.RecordsPrice

/-! # Last-price margins for the lifted witnesses at ratio four -/

@[expose] public section
noncomputable section

namespace Cerny.Four

open Stat Rowan Finset

universe u

variable {n d B t k : ℕ} {ι : Type u} {A : DFA ι (Fin n)}
    {X Z V : Finset (Fin n)} {G : Draw ι} {ρ a δ : ℝ}

open Chart

variable {H M : ℕ} {T Y R : Finset (Fin n)} {w u D : List ι}
    {U : Draw ι} {p : Fin n → ℝ} {b p₀ e : ℝ}

structure Price (A : DFA ι (Fin n)) (X Y : Finset (Fin n)) (D : List ι) (H M : ℕ)
    (ρ : ℝ) (w : List ι) (p₀ b : ℝ) : Prop where
  opt : A.PriceMinimizer p₀ w
  slope : 0 ≤ p₀
  positive : 0 < b
  scale : b⁻¹ * X.card = (A.rank w:ℝ)
  upper : b ≤ 41/10
  tiny : ρ ≤ 1/50
  fee : 20*(p₀*H) + A.rank w*ρ ≤ 1/32000
  cutoff : 0 < M
  budget : 38*(4*(p₀*w.length + p₀*H + A.rank w*ρ)) + n/(M:ℝ) + 2*(p₀*D.length) ≤
    3/100*A.rank w
  prot : A.Protected (A.fullImage w) H
  fans : ∀ x y, x ≠ y → A.FanAt x y (A.fullImage w) (2*M+1) H
  rare : (ρ+1/(A.rank w:ℝ)) * (Kernel.wide A Y D 1).card ≤ 1/100

end Cerny.Four

