/- All temporal placements on the hard grid are exact. Horizontal placements differ by a first time difference only. -/
import FH.P12_Vessel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v : ℕ}
variable {f g e : Sheet} {S : Finset Pos}
variable {F : Field} {P : Sheet}
variable {H : Observer} {o : Fin 3} {Q : Box}
variable {p q : Pos} {fl : FreeList} {R : Patch} {τ₀ : ℝ} {hb : 0 < R.b}
variable {test : Test} {d : Depth} {x : Sheet}

namespace Thin

def rigid (H : Observer) (o : Fin 3) := turn o (slide (offset o) (hard H o))

theorem discrepancy (h : Honest μ H) (hm : Paid μ (massBound H) M)
    (o : Fin 3) (a b : ℕ) :
    Variation μ (plate a b ((field H o).nx - rigid H o)) (a*(M+M)) := by
  by_cases ht : o = 2
  · subst o
    have h₀ := hm.nn
    intro S
    have := (Paid.const μ (le_refl 0)).cost (show 0 ≤ (a:ℝ)*(M+M) by positivity)
    simpa [rigid,field,soft,offset,plate] using this
  have he : (field H o).nx - rigid H o = back (turn o (fractionSheet H o)) := by
    have hr : rot o (-Z) = -Z := by fin_cases o <;> first | rfl | contradiction
    funext fl p
    simp only [field,soft,ht,if_false,rigid,offset,slide_zero,Pi.sub_apply,turn,
      Pi.add_apply,back,slide_apply,rot_add,hr,add_sub_cancel_left]
  rw [he,plate,back_roll]
  have hv := (fraction_tv h.graph h.moves hm o).turns o
  exact ((hv.tr _).sub ((hv.tr _).tr _)).interval _ _

theorem avg (h : Variation μ f M) (hn : 0 < n) :
    Variation μ (mix X n f) M := by
  intro S
  have hp : 0 < (n:ℝ) := by positivity
  have t := (h.interval X n S).mul (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  simpa only [mix_eval,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hp),
    ←Finset.mul_sum,inv_mul_cancel_left₀ hp.ne'] using t

def mismatch (R : Patch) (H : Observer) (o : Fin 3) (k : ℕ) : Sheet :=
  mix X (2^k) (plate R.a R.b ((field H o).nx - rigid H o))

theorem mismatch_mass (h : Honest μ H) (hm : Paid μ (massBound H) M)
    (R : Patch) (o : Fin 3) (k : ℕ) :
    Variation μ (mismatch R H o k) (R.a*(M+M)) :=
  avg (discrepancy h hm _ _ _) (Nat.two_pow_pos _)

end Thin
#print axioms Thin.mismatch_mass
end FH.QG.SH.MF.Tr
