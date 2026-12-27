/-
A local contraction of the cut window gives the word comparison of the
torus relay. All exterior factors are common, zero densities included.
-/
import FH.P84T_Votes
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.HX.Sh hiding tmE
open FH.RiskH.Translate hiding sites
open FH.P84A (TemplateT MixT LocalCut Offset shiftT spaceT clockT)
open FH.RiskF
open FH.P84R (expW)
open FHG (Fld)

/-- division of the old flags: outer ones, ones read inside the cut in some
period image, and a rest that is dropped -/
structure Share (d J : ℕ) (Q : Box) (Fl : List FHG.Flag) (Fi : List (Offset × FHG.Flag))
    (Fo : List FHG.Flag) : Prop where
  outer : ∀ F ∈ Fo, Clearly d J Q F
  inner : ∀ p ∈ Fi, Nested d J Q p.1 p.2
  sub : ∀ f : FHG.Flag → ℝ≥0∞, (∀ F,f F ≤ 1) →
    (Fl.map f).prod ≤ (Fo.map f).prod * (Fi.map fun p => f p.2).prod

def housedFlag (p : Offset × FHG.Flag) (d J : ℕ) : FHG.Flag :=
  relocate (spaceT d p.1) (clockT J p.1) p.2

def localFlags (d J : ℕ) (Fi : List (Offset × FHG.Flag)) := Fi.map fun p => housedFlag p d J

def fullCharge (Q : Box) (M : FHG.Graph) : ℝ :=
  ∑ e, if FHG.Full Q M e then (M.edge e).charge else 0
def premiumT (Fl : List FHG.Flag) : ℝ := (Fl.map fun F => F.rho * F.r ^ (3/2:ℝ)).sum

/-- the vote of the extra flag, with one for no flag -/
def ask (P : Params) (H : ℝ≥0∞) (Q : Box) (r : Record) (M : FHG.Graph) :
    Option FHG.Flag → FreeList → ℝ≥0∞
  | none, _ => 1
  | some F, l => F.prob actual P H ⟨Q,r,M,l,false⟩

def LocalPrice (P : Params) (H : ℝ≥0∞) (g : ℝ) (y : Fld) (Φ : FHG.MPot) (Q : Box)
    (M : FHG.Graph) (Fi : List FHG.Flag) (e : Option FHG.Flag) (q : ℝ≥0∞) : Prop :=
  ∀ r : Record, Admitted P H Q r → r.caps.Perm (FHG.capsOf actual Q M) →
    FHG.Zw actual P g y.vec Φ .open_ Q r M H Fi (fun l => FHG.skewF y l * ask P H Q r M e l) ≤
      q * FHG.ZoF P g y.vec Φ .open_ Q r (FHG.skewF y)

variable {d J : ℕ} {G : FHG.Graph} {Q : Box} {L I : List Ev} {j : PA.KT d}
  {P : Params} {H : ℝ≥0∞} {g : ℝ} {y : Fld} {Φ : FHG.MPot} {M : FHG.Graph}

/-- all votes of the local window as a function of the inner list -/
def localVotes (P : Params) (H : ℝ≥0∞) (Q : Box) (r : Record) (M : FHG.Graph)
    (Fi : List FHG.Flag) (e : Option FHG.Flag) : Pay := fun I =>
  (Fi.map fun F => F.prob actual P H ⟨Q,r,M,pack I,false⟩).prod * ask P H Q r M e (pack I)

theorem flag_borel (P : Params) (H : ℝ≥0∞) (Q : Box) (r : Record) (M : FHG.Graph) (F : FHG.Flag) :
    Borel (fun I => F.prob actual P H ⟨Q,r,M,pack I,false⟩) := by
  intro n e
  simp only [pack_lst]
  have h := FH.U.prob_meas (K.measOk_of (K.rkK_M b₀)) P H (FH.T.tF F) Q r (FH.T.tG M) n e
  convert h using 2 with t
  exact (FH.T.prob_eq (FH.W.rkF (K.rkK b₀)) P H F ⟨Q,r,M,⟨n,t,e⟩,false⟩).symm

theorem votes_borel (Fi : List FHG.Flag) (e : Option FHG.Flag) (r : Record) :
    Borel (localVotes P H Q r M Fi e) := by
  have a : Borel (fun I => (Fi.map fun F => F.prob actual P H ⟨Q,r,M,pack I,false⟩).prod) := by
    induction Fi with
    | nil => exact fun _ _ => measurable_const (a:=1)
    | cons F Fi ih => exact fun n k => (flag_borel P H Q r M F n k).mul (ih n k)
  intro n k
  refine (a n k).mul ?_
  cases e with
  | none => exact measurable_const (a:=1)
  | some F => exact flag_borel P H Q r M F n k

theorem cell_borel (m : K.PMeas Φ) (N : FHG.Marks) (w w' : Word) (pres : List Timed) :
    Borel (cell P g y (FHG.PhiOnM Φ Q .open_ N) Q w w' pres) := by
  intro n e
  have t : ∀ t : Fin n → ℝ, twist y (lst t e) =
      ∏ i, ENNReal.ofReal (1+y.s*FHG.skw y.hor (e i)) := fun t => by rw [← twist_lst]; rfl
  unfold cell
  simp only [t,lst,← weight_wL]
  exact (K.wt_meas P g y.vec m .open_ N Q w w' pres e).mul measurable_const

theorem old_kernel (z : TemplateT d J Q G L j) (Fi : List FHG.Flag) (e : Option FHG.Flag)
    (M : FHG.Graph) :
    FHG.Zw actual P g y.vec Φ .open_ Q (z.wall actual M) M H Fi
      (fun l => FHG.skewF y l * ask P H Q (z.wall actual M) M e l) =
    expE (-fullCharge Q M + premiumT Fi) *
      (FHG.er (g^FHG.nSrc Q M * Real.exp (FHG.edgeX Q 1 M fun _ => y.vec)) *
        mass Q (fun I => oldCell P g y Φ z M I * localVotes P H Q (z.wall actual M) M Fi e I)) := by
  have p : FHG.presG Q (z.wall actual M) M = FHG.presG Q z.bare M := by
    rw [← FH.T.presG_eq,← FH.T.presG_eq]
    exact z.pres actual M _
  unfold FHG.Zw FHG.ZG
  rw [p]
  have k := kernel_mass P g y (FHG.PhiOnM Φ Q .open_ M.marks) Q z.start z.stop
    (FHG.presG Q z.bare M) (fun l => (Fi.map fun F => F.prob actual P H
      ⟨Q,z.wall actual M,M,l,false⟩).prod * ask P H Q (z.wall actual M) M e l)
  refine congrArg₂ (· * ·) rfl (congrArg₂ (· * ·) rfl ?_)
  refine Eq.trans ?_ k
  congr 1
  funext l
  exact mul_left_comm _ _ _

theorem new_kernel (z : TemplateT d J Q G L j) (M : FHG.Graph) :
    FHG.ZoF P g y.vec Φ .open_ Q (z.wall actual M) (FHG.skewF y) =
      mass Q (newCell P g y Φ z M) := by
  have k := kernel_mass P g y (FHG.PhiOnM Φ Q .open_ []) Q z.start z.stop
    (z.wall actual M).timed (fun _ => 1)
  simp only [mul_one] at k
  exact k

#print axioms votes_borel
#print axioms cell_borel
#print axioms old_kernel
#print axioms new_kernel
end P84T
