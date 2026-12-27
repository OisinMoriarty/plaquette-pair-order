import FH.S22_Nearby
import FH.F_Cite4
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
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}

def Centered (X₀ : V3) (p : Pos) (u : ℝ) : Prop :=
  |(p.1:ℝ)-X₀.1| ≤ 3*u ∧ |(p.2.1:ℝ)-X₀.2.1| ≤ 3*u ∧ |(p.2.2:ℝ)-X₀.2.2| ≤ 3*u

theorem along_site {i k : ℤ} {r : Bool} {x z : ℝ}
    (s : 256 ≤ u) (hz : z ∈ Set.Icc (-(1/8*u)) (1/8*u))
    (a : 0 ≤ k) (b : k ≤ Lof u) :
    |((rndR i r (x+1/2+z-Lof u/2) + k : ℤ):ℝ) - x| ≤ 3*u := by
  have a' : (0:ℝ) ≤ k := by exact_mod_cast a
  have b' : (k:ℝ) ≤ Lof u := by exact_mod_cast b
  have c := abs_le.mp (rndR_near i r (x+1/2+z-Lof u/2))
  have t := abs_le.mp (Lof_near (u:=u) (by linarith))
  rw [Int.cast_add,abs_le]
  constructor <;> linarith [hz.1,hz.2]

theorem centered_origin (hw : R12.Fits W₀ (cand ph X₀ u v₀) tile)
    (s : 256 ≤ u) (hv : v₀ ∈ cubeS (1/8) u) :
    Centered X₀ (W₀.origin (cand ph X₀ u v₀)) u := by
  have h := hw.right
  have a := hw.back
  have b := hw.up
  simp only [cand,if_pos (by linarith : 0 < u)] at h a b
  refine ⟨along_site (i:=ph.o.1) (r:=ph.up1) s hv.1 hw.left (by omega),
    along_site (i:=ph.o.2) (r:=ph.up2) s hv.2.1 hw.front (by omega),?_⟩
  let t := X₀.2.2 + v₀.2.2 - u/2 + W₀.t
  change |(⌊t⌋:ℝ) - X₀.2.2| ≤ _
  rw [abs_le]
  have p : -u ≤ t-X₀.2.2 ∧ t-X₀.2.2 ≤ u := by
    dsimp [t];constructor <;> linarith [hw.down,hw.duration,hv.2.2.1,hv.2.2.2]
  constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]

#print axioms centered_origin
end FH.S22
