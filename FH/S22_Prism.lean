import FH.R22_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
def shiftZ (o : Fin 3) : Pos := if o = 2 then -Z else 0
def rawHard (H : Observer) (o : Fin 3) := turn o (slide (shiftZ o) (hard H o))
def register (o : Fin 3) (p : Pos) := rot o p + shiftZ o

def prism (o : Fin 3) (p : Pos) (hd : 0 < d) (a : ℕ) (hb : 0 < b) :=
  if o = 0 then brick (register o p) d a b hb else
    if o = 1 then brick (register o p) a d b hb else
      brick (register o p) b a d hd

def bulk (H : Observer) (o : Fin 3) (d a b : ℕ) :=
  mix X d (plate a b (rawHard H o))

theorem prism_vol (o : Fin 3) (p : Pos) (hd : 0 < d) (a : ℕ) (hb : 0 < b) :
    (prism o p hd a hb).vol = (d:ℝ)*a*b := by
  fin_cases o <;> simp [prism,brick,Box.vol,mul_comm,mul_left_comm]

theorem prism_mem {w : V3} (hd : 0 < d) (hb : 0 < b) :
    w ∈ region (prism o p hd a hb) ↔
      rot o (slot w - shiftZ o)-p ∈ grid 0 d a b := by
  fin_cases o <;> simp [prism,brick_mem,grid_mem,register,rot,shiftZ,Z] <;> omega

#print axioms prism_mem
end FH.S22
