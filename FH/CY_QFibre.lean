/-
Regroup the path potential by hull and count its sum via the cover.
-/
import FH.CY_QBall
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

def classValue (U : Pot (pmC d J P hor)) (ω : HB d J) (G : Finset (MkB d J))
    (Y : Fld) (T : Finset (Pl d × Fin J)) : ℝ :=
  ∑' a : U.ι, if hul (d:=d) (J:=J) (U.sup a) = T then (U.val a ω G Y).re else 0

structure Accounting (U : Pot (pmC d J P hor)) (Y : Fld) : Prop where
  small : ∀ a, Tight d J (hul (d:=d) (J:=J) (U.sup a))
  sum : ∀ ω G, Summable (fun a => ‖U.val a ω G Y‖)

theorem pay_plan (F : Fam (pmC d J P hor) g) (hc : c.Ok) (h₁ : 1 ≤ R₀)
    (hne : ∀ b, ((stage c R₀ F i).1.sup b).Nonempty)
    (hU : FH.C.C17 c R₀ i (stage c R₀ F i).1)
    (hp : PotOkC agB c R₀ i (stage c R₀ F i).1)
    (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (hr : ∀ j < i, 0 ≤ c.Rj R₀ j)
    (hper : ∀ j < i, 8*(4*c.Rj R₀ j+1) < min (d:ℝ) J) :
    Accounting (stage c R₀ F i).1 Y₀ :=
  ⟨support_small F hr hper hne,FH.PF.CN.val_sum hc h₁ hU hp hne hy⟩

theorem Accounting.support (h : Accounting U Y₀)
    (hne : classValue U ω G Y₀ T ≠ 0) : Tight d J T := by
  by_contra hn
  apply hne
  unfold classValue
  have hx : ∀ a, hul (d:=d) (J:=J) (U.sup a) ≠ T := fun a he => hn (he ▸ h.small a)
  simp only [if_neg (hx _),tsum_zero]

theorem Accounting.summable (h : Accounting U Y₀)
    (ω : HB d J) (G : Finset (MkB d J)) (T : Finset (Pl d × Fin J)) :
    Summable (fun a : U.ι =>
      if hul (d:=d) (J:=J) (U.sup a) = T then (U.val a ω G Y₀).re else 0) := by
  refine Summable.of_norm_bounded (h.sum ω G) fun a => ?_
  split
  · rw [Real.norm_eq_abs]
    exact Complex.abs_re_le_norm _
  rw [norm_zero];exact norm_nonneg _

theorem Accounting.group (h : Accounting U Y₀) (ω : HB d J) (G : Finset (MkB d J)) :
    ∑ T, classValue U ω G Y₀ T = (U.tot Y₀ ω G).re := by
  have hs := Complex.hasSum_re (h.sum ω G).of_norm.hasSum
  unfold classValue
  rw [← Summable.tsum_finsetSum fun T _ => h.summable ω G T]
  refine Eq.trans ?_ hs.tsum_eq
  exact tsum_congr fun a => by simp

theorem Accounting.cover (h : Accounting U Y₀) (ω : HB d J) (G : Finset (MkB d J)) :
    (∑' X, kap d J (tcells d J) X * classValue U ω G Y₀ (projection d J X)) =
      (U.tot Y₀ ω G).re :=
  (mass_sum (fun _ => h.support)).tsum_eq.trans (h.group ω G)

#print axioms Accounting.cover
end FH.CY.GT
