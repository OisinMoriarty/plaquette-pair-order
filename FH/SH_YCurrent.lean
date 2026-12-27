/-
  Physical current components. Horizontal jumps use the site at the positive end of the bond. An oriented edge is split at its time midpoint.
-/
import FH.SH_YVertMeas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}

def anchor : FreeEvent → Site
  | .move x h .. => nbr x h
  | .pin x .. => x

def upperEnd (x y : Site) : Site := (max x.1 y.1,max x.2 y.2)

def mid (a d : Node) := (a.time + d.time) / 2

def horizontal (β : Subfield) (y : Ev) := BR.mvE (β (anchor y.2) y.1) y.2

def edgeWire (β : Subfield) (a d : Node) : ℝ :=
  (∫ t in a.time..mid a d, β a.site t 2) + (∫ t in mid a d..d.time, β d.site t 2)

def edgeFlow (β : Subfield) (a d : Node) : ℝ :=
  let v := β (upperEnd a.site d.site) (mid a d)
  (((d.site.1 - a.site.1 : ℤ):ℝ) * v 0 + ((d.site.2 - a.site.2 : ℤ):ℝ) * v 1) +
    edgeWire β a d

def flow (β : Subfield) (G : Graph) (e : Fin G.E) : ℝ :=
  let E := G.edge e
  (E.ne : ℝ) * edgeFlow β (G.node E.tl) (G.node E.hd)

def currentField (P : Params) (G : Graph) (β : Subfield) : Tilt G :=
  ⟨horizontal β, flow β G, vertical P β⟩

theorem anchor_in {e : FreeEvent} (h : e.ok Q.sites) : anchor e ∈ Q.sites := by
  cases e with
  | move => exact h.2.1
  | pin => exact h.1

theorem upperEnd_in {x y : Site} (hx : x ∈ Q.sites) (hy : y ∈ Q.sites) : upperEnd x y ∈ Q.sites := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico,upperEnd] at hx hy ⊢
  omega

theorem UnitField.mv (h : UnitField β) {y : Ev} (he : y.2.ok Q.sites) :
    horizontal β y ≤ 1 :=
  (le_abs_self _).trans ((move_le he _).trans (h.unit _ _))

theorem UnitField.meas_mv (h : UnitField β) (e : FreeEvent) : Measurable fun t => horizontal β (t,e) := by
  cases e with
  | move x o p q r s₁ =>
    cases o <;> simp only [horizontal,BR.mvE,Bool.false_eq_true,if_false,if_true] <;>
      exact (h.meas _ _).mul_const _
  | pin => simp [horizontal,BR.mvE]

theorem UnitField.isMeas (h : UnitField β) (P : Params) (G : Graph) :
    IsMeas (currentField P G β) := ⟨h.meas_mv,fun Q lam => h.vertical_meas P Q lam G⟩

theorem UnitField.addVert (h : UnitField β) (P : Params) (G : Graph) :
    AddVert (currentField P G β) :=
  fun D p => h.vertical_split P D _ _ p.word

theorem UnitField.ceiling (h : UnitField β) (P : Params) (G : Graph) {V : ℝ}
    (hV : 2 + |P.ν| ≤ V) : Ceiling (currentField P G β) V :=
  fun Q a l => (le_abs_self _).trans ((h.vertical_bound P Q a l).trans
    (mul_le_mul_of_nonneg_right hV (volume_nn Q)))

#print axioms UnitField.isMeas
#print axioms UnitField.addVert
#print axioms UnitField.ceiling
end FH.QG.SH.MF
