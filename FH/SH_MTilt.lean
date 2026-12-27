/-
  Local field on moves, graph displacements and occupations, and the associated list density.
-/
import FH.SH_MEdge
import FH.U_B8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

open FH.BR

structure Tilt (G : Graph) where
  mv : Ev → ℝ
  edge : Fin G.E → ℝ
  vert : Box → Word → List Timed → ℝ

def AddVert (F : Tilt G) : Prop :=
  ∀ {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
    {lam : Record} {ℓ L : List Ev} {u v : ι → Word},
    Dv I B Q S → Paths I B Q lam G L ℓ u v →
    F.vert Q lam.wlo (events lam Q G ℓ) =
    ∑ i ∈ I, F.vert (B i) (u i) (act (B i) lam G L ℓ (u i) (v i))

structure IsMeas (F : Tilt G) : Prop where
  mv : ∀ e, Measurable fun t => F.mv (t,e)
  vert : ∀ Q lam (n : ℕ) (e : Fin n → FreeEvent),
    Measurable fun ts : Fin n → ℝ => F.vert Q lam.wlo (events lam Q G (lst ts e))

def energy (c : Case) (E : ExtM) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (F : Tilt G) (ℓ : List Ev) : ℝ :=
  net Q G F.edge + premium Fl +
  c.P.τ * c.P.μ * occupation Q lam.wlo (events lam Q G ℓ) + pot c.Φ E Q lam G ℓ +
  F.vert Q lam.wlo (events lam Q G ℓ)

def rate (c : Case) (F : Tilt G) (y : Ev) : ℝ :=
  amplitude c.P c.g y.2 * Real.exp (F.mv y)

open Classical in
def cash (rk : RankRule) (c : Case) (E : ExtM) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (F : Tilt G) (ℓ : List Ev) : ℝ≥0∞ :=
  if Valid Q lam G ℓ then er (c.g ^ nSrc Q G) * er (ℓ.map (rate c F)).prod *
    er (Real.exp (energy c E Q lam G Fl F ℓ)) * odds rk c.P c.H Fl Q lam G ℓ
  else 0

theorem g_nonneg (c : Case) : 0 ≤ c.g := (FH.U.gOf_nn c.Hact).1
theorem g_le (c : Case) : c.g ≤ 1 := (FH.U.gOf_nn c.Hact).2

theorem rate_nn (c : Case) (F : Tilt G) (y : Ev) : 0 ≤ rate c F y := by
  have := c.P.hτ
  have := g_nonneg c
  unfold rate
  cases y.2 <;> simp only [amplitude] <;> positivity

theorem prod_nn (f : Ev → ℝ) (h : ∀ y, 0 ≤ f y) (ℓ : List Ev) : 0 ≤ (ℓ.map f).prod := by
  induction ℓ with
  | nil => exact zero_le_one
  | cons y ℓ ih => exact mul_nonneg (h y) ih

theorem rate_prod (c : Case) (F : Tilt G) (b : Fin 3 → ℝ) (ℓ : List Ev) :
    (ℓ.map (rate c F)).prod = (ℓ.map (ampL c.P c.g b)).prod *
    Real.exp ((ℓ.map fun y => F.mv y - mvE b y.2).sum) := by
  induction ℓ with
  | nil => simp
  | cons y ℓ ih =>
    simp only [List.map_cons,List.prod_cons,List.sum_cons,ih,Real.exp_add]
    unfold rate ampL
    rw [Real.exp_sub]
    field_simp

#print axioms rate_nn
#print axioms rate_prod
end FH.QG.SH.MF
