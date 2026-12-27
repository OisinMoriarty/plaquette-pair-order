import FH.H22_Honors
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R W : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K Z t s d r α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i : Ix} {x y z u v a b : Vec} {J f : Vec → Vec}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
    {τ : Type} {E : ℕ → Finset τ} {g : ℕ → τ → Box}
def low (Q : Box) : Vec := ![x0 Q,y0 Q,Q.t0]
def high (Q : Box) : Vec := ![x1 Q,y1 Q,Q.t1]
def ext (Q : Box) : Vec := ![Q.L1,Q.L2,Q.len]
def loc (Q : Box) (x : Vec) : Vec := fun o => (x o - low Q o) / ext Q o
def loc3 (Q : Box) (x : V3) : Vec := loc Q ![x.1,x.2.1,x.2.2]
def atHome (Q : Box) (x : Vec) : V3 :=
  (x0 Q + Q.L1*x 0,y0 Q + Q.L2*x 1,Q.t0 + Q.len*x 2)

def bottom (Q R : Box) := loc Q (low R)
def top (Q R : Box) := loc Q (high R)
def inner (Q R : Box) := Set.pi Set.univ fun o => Set.Ioo (bottom Q R o) (top Q R o)

theorem side_diff (Q : Box) (o : Fin 3) : high Q o - low Q o = ext Q o := by
  fin_cases o <;> simp [high,low,ext,x0,x1,y0,y1,Box.t1]

theorem ext_nn (Q : Box) (o : Fin 3) : 0 ≤ ext Q o := by
  fin_cases o
  · exact Nat.cast_nonneg _
  · exact Nat.cast_nonneg _
  · exact Q.hlen.le

theorem ext_pos (h : H22.Thick Q) (o : Fin 3) : 0 < ext Q o := by
  fin_cases o
  · exact (half_pos h.left.1).trans_le h.left.2.1
  · exact (half_pos h.right.1).trans_le h.right.2.1
  · exact Q.hlen

theorem loc_site (x : Site) (t : ℝ) :
    loc3 Q (point x t) = H22.position Q x t := by
  funext i
  fin_cases i <;> rfl

theorem mem_inner :
    x ∈ inner Q R ↔ ∀ o, bottom Q R o < x o ∧ x o < top Q R o := by
  simp [inner,Set.mem_pi]

#print axioms side_diff
end FH.R22
