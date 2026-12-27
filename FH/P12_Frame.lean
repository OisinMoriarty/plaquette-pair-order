/- A face tile registered as a translated half-open rectangle. The spatial plane is half a step below its positive site. -/
import FH.P12_Gate
import FH.SH_JRegister
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

abbrev Panel := FH.QG.SH.Avg.Patch

def axisOf : Face → Fin 3
  | .x1lo | .x1hi => 0
  | .x2lo | .x2hi => 1
  | .tlo | .thi => 2

def sgn (f : Face) := -(inw f)

def normal (W : Panel) (V : Box) := if W.dir = 0 then ((V.x1+W.x:ℤ):ℝ)-1/2
  else if W.dir = 1 then ((V.x2+W.y:ℤ):ℝ)-1/2 else V.t0+W.t

def rx (W : Panel) (V : Box) (x : ℝ) :=
  ((V.x1+W.x:ℤ):ℝ) ≤ x+1/2 ∧ x+1/2 < ((V.x1+W.x:ℤ):ℝ)+W.w

def ry (W : Panel) (V : Box) (y : ℝ) :=
  ((V.x2+W.y:ℤ):ℝ) ≤ y+1/2 ∧ y+1/2 < ((V.x2+W.y:ℤ):ℝ)+W.h

def rt (W : Panel) (V : Box) (t : ℝ) := V.t0+W.t ≤ t ∧ t < V.t0+W.t+W.dt

def hit (W : Panel) (V : Box) (z : V3) :=
  if W.dir = 0 then ry W V z.2.1 ∧ rt W V z.2.2
  else if W.dir = 1 then rx W V z.1 ∧ rt W V z.2.2
  else rx W V z.1 ∧ ry W V z.2.1

def st (x : Site) (t : ℝ) : V3 := (x.1,x.2,t)

structure Fits (W : Panel) (V : Box) (T : Tile) : Prop where
  dir : W.dir = axisOf T.f
  norm : facePlane V T.f = normal W V
  foot : ∀ x t, faceFoot T.f x t ∈ T.region V ↔ hit W V (st x t)
  geo : ∀ z, tang T.f z ∈ T.region V ↔ hit W V z
  left : 0 ≤ W.x
  right : W.x+W.w ≤ V.L1
  front : 0 ≤ W.y
  back : W.y+W.h ≤ V.L2
  down : 0 ≤ W.t
  duration : 0 ≤ W.dt
  up : W.t+W.dt ≤ V.len

theorem half_iff (i j : ℤ) (k : ℕ) :
    ((j:ℝ) ≤ i+1/2 ∧ (i:ℝ)+1/2 < j+k) ↔ i ∈ Finset.Ico j (j+k) := by
  rw [Finset.mem_Ico]
  constructor
  · rintro ⟨hl,hu⟩
    have hi : j < i+1 := by exact_mod_cast (show (j:ℝ) < i+1 by linarith)
    exact ⟨by omega,by exact_mod_cast (show (i:ℝ) < j+k by linarith)⟩
  · rintro ⟨hl,hu⟩
    have h₁ : (j:ℝ) ≤ i := by exact_mod_cast hl
    have h₂ : (i:ℝ)+1 ≤ j+k := by exact_mod_cast (show i+1 ≤ j+k by omega)
    constructor <;> linarith

theorem rx_int (W : Panel) (V : Box) (i : ℤ) :
    rx W V i ↔ i ∈ Finset.Ico (V.x1+W.x) (V.x1+W.x+W.w) := half_iff _ _ _

theorem ry_int (W : Panel) (V : Box) (i : ℤ) :
    ry W V i ↔ i ∈ Finset.Ico (V.x2+W.y) (V.x2+W.y+W.h) := half_iff _ _ _

#print axioms half_iff
end FH.QG.SH.MF.Tr.R12
