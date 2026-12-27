/-
  The list functional agrees exactly with the tilted graph kernel. Extra scalar observables can be inserted in the same identity.
-/
import FH.SH_MCut
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}


open Classical in
def aggregate (Q : Box) (G : Graph) (r : Fin G.E → ℝ) : ℝ :=
  ∑ e, if Full Q G e then r e else 0

def charges (Q : Box) (G : Graph) : ℝ :=
  aggregate Q G fun e => (G.edge e).charge

def change (P : Params) (F : Tilt G) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (ℓ : List Ev) :=
  aggregate Q G F.edge - edgeX Q 1 G (fun _ => b) + work P F b Q lam ℓ

theorem net_eq (Q : Box) (G : Graph) (r : Fin G.E → ℝ) :
    net Q G r = aggregate Q G r - charges Q G := by
  classical
  unfold net charges aggregate
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by split <;> simp

theorem cash_change (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (Fl : List Flag) (F : Tilt G)
    (b : Fin 3 → ℝ) (ℓ : List Ev) (x : ℝ≥0∞) :
    cash rk c E Q lam G Fl F ℓ * x =
      er (Real.exp (-charges Q G + premium Fl)) *
      (er (c.g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => b)) *
        (base c E Q lam G b ℓ *
          (odds rk c.P c.H Fl Q lam G ℓ * (er (Real.exp (change c.P F b Q lam ℓ)) * x)))) := by
  have he : net Q G F.edge + premium Fl + work c.P F b Q lam ℓ =
      (-charges Q G + premium Fl) + edgeX Q 1 G (fun _ => b) + change c.P F b Q lam ℓ := by
    rw [net_eq,change]; ring
  rw [cash_eq rk c E Q hp G Fl F b,he,← er_exp,← er_exp,
    ENNReal.ofReal_mul (pow_nonneg (g_nonneg c) _)]
  ac_rfl

theorem exchange (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (Fl : List Flag) (F : Tilt G)
    (b : Fin 3 → ℝ) (x : Pay) :
    mass Q (fun ℓ => cash rk c E Q lam G Fl F ℓ * x ℓ) =
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun fl =>
      er (Real.exp (change c.P F b Q lam (lst fl.2.1 fl.2.2))) * x (lst fl.2.1 fl.2.2)) := by
  rw [mass_eq,Zw,ZG,kernelF]
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => tsum_congr fun e => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ts => ?_
  rw [cash_change rk c E Q hp G Fl F b,base_eq,odds_eq rk c.P c.H Fl Q hp]
  rfl

theorem mass_change (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) {lam : Record}
    (hp : plain lam) (G : Graph) (Fl : List Flag) (F : Tilt G) (b : Fin 3 → ℝ) :
    mass Q (cash rk c E Q lam G Fl F) =
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun fl =>
      er (Real.exp (change c.P F b Q lam (lst fl.2.1 fl.2.2)))) := by
  simpa only [mul_one] using exchange rk c E Q hp G Fl F b (fun _ => 1)

#print axioms exchange
#print axioms mass_change
end FH.QG.SH.MF
