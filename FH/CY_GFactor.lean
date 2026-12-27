/-
The amplitude factor for prescribed sources and the product of free skew terms.
-/
import FH.CY_GOcc
import FH.PD_B3
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

theorem factors (G : Finset (MkB d J)) (w : PA.KT d) (ev : Fin n → EvT d)
    (ts : Fin n → ℝ) (b : Ac d → ℝ) :
    (∏ i, b ((hc (unB G) w ev ts).1.2.2 i)) =
      (∏ i, b (.inl (ev i))) * ∏ z ∈ G, z.act.elim 1 (fun a => b a.2) := by
  let r := fun a : ℝ × Ac d => b a.2
  rw [pr_acs (hc _ _ _ _) r,← unB_prod]
  unfold hc
  rw [acs_mkH',((skt_pm _).map r).prod_eq,List.map_append,List.prod_append,
    List.map_ofFn,List.prod_ofFn]
  rfl

theorem amplitude_eq (G : Finset (MkB d J)) (w : PA.KT d) (ev : Fin n → EvT d)
    (ts : Fin n → ℝ) (P : Params) (g : ℝ) :
    (∏ i, am P g ((hc (unB G) w ev ts).1.2.2 i)) =
      (∏ i, amplitude P g (ev i).1) * g ^ srcs G := by
  rw [factors G w ev ts (am P g),srcs,← Finset.prod_const,Finset.prod_filter]
  congr 1
  refine Finset.prod_congr rfl fun z _ => ?_
  cases z <;> simp [MkB.act,MkB.src,am]

theorem field_eq (G : Finset (MkB d J)) (w : PA.KT d) (ev : Fin n → EvT d)
    (ts : Fin n → ℝ) (f : FHG.Fld) :
    (∏ i, taR d f ((hc (unB G) w ev ts).1.2.2 i)) =
      Real.exp (∑ i, dsp f (ev i).1) * (∏ i, (1 + f.s * FHG.skw f.hor (ev i).1)) := by
  rw [factors G w ev ts (taR d f),Real.exp_sum,← Finset.prod_mul_distrib]
  have one : ∀ z : MkB d J, z.act.elim 1 (fun a => taR d f a.2) = 1 := by
    intro z;cases z <;> rfl
  simp only [one,Finset.prod_const_one,mul_one]
  rfl

#print axioms field_eq
end FH.CY.GT
