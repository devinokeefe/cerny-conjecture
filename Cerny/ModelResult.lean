module

public import Cerny.ModelChoose
public import Cerny.ModelBound

/-!
# Common linear model (54)–(60). The finite comparison

This combines the lower projection bound with the upper rank from the
tuple on the same sample set. No restrictions on the integer chart ratio
are used.
-/

@[expose] public section
noncomputable section

namespace Cerny.Model

universe u

theorem bound : Bound.{u} := by
  intro n H d K ι A Y Z a L R W V C α ε E ε' f t M J r e δ η
    hn hd hC hw he0 he hδ hη hη' hfit
  obtain ⟨I,hI,hi,hl⟩ := f.choose hn hd hC hw he0 he hδ
  have hδ' : 0 ≤ δ := by
    have ha := f.positive
    have hp := f.nonneg
    exact le_trans (by positivity) hδ
  exact hl.trans (t.upper f.connected f.sync hi hI hδ' hη hη' hfit)

end Cerny.Model
