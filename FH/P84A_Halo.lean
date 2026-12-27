/-
All small supports meeting the chosen domain lie inside the finite lift and avoid every other copy of the cut.
-/
import FH.P84A_Center
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.RiskF
variable {i i' j : PA.KT d} {B : FHG.Graph} {N : List Timed}

open FH.DT FH.BR
variable {X Y E : Finset Cell} {z z' : Cell} {o : Offset} {a : Site} {r : ℤ}
  {Φ : FHG.MPot} {ε : ℝ} {M M' : FHG.Marks}

def nearAxis (n : ℕ) (a z : ℤ) := 2*a-n ≤ 2*z ∧ z < a+n

def nearCut (d J : ℕ) (V : Box) (z : Cell) :=
  nearAxis d V.x1 z.1.1 ∧ nearAxis d V.x2 z.1.2 ∧ nearAxis J ⌊V.t0⌋ z.2

theorem near_of_anchor (m : 4*cdiam X < min d J) (k : z' ∈ regionT d J V) (l : z' ∈ X)
    (b : z ∈ X) : nearCut d J V z := by
  simp only [regionT,Finset.mem_product,mem_bxS,originT,Finset.mem_Ico] at k
  have u := dist_le b l
  unfold cdist at u
  unfold nearCut nearAxis
  omega

theorem near_of_kap (k : kap d J (regionT d J V) X ≠ 0) (b : z ∈ X) : nearCut d J V z := by
  obtain ⟨m,w,h,j⟩ := kap_mem k
  exact near_of_anchor m h j b

theorem near_axis_unwrap {n : ℕ} {a z u : ℤ}
    (h : 8 ≤ n) (r : nearAxis n a z) (e : z % n = u % n) (l : a ≤ u)
    (t : 4*(u-a) < (n:ℤ)+4) : z = u := by
  unfold nearAxis at r
  exact close_mod (d:=n) (by omega) e

namespace Centered
variable (p : Centered d J V)
include p

theorem elapsed (q : V.t0 < t ∧ t < V.t1) :
    ⌊V.t0⌋ ≤ ⌊t⌋ ∧ 4*(⌊t⌋-⌊V.t0⌋) < (J:ℤ)+4 := by
  refine ⟨Int.floor_le_floor q.1.le,?_⟩
  have w : (d:ℝ) ≤ J := by exact_mod_cast p.tall
  have h : 4*((⌊t⌋:ℝ)-(⌊V.t0⌋:ℝ)) < (J:ℝ)+4 := by
    unfold Box.t1 at q
    linarith [p.length,Int.lt_floor_add_one V.t0,Int.floor_le t]
  exact_mod_cast h

theorem window (k : nearCut d J V z) : WindowC d J z := by
  have c := p.sites _ p.corner_in
  have a : -(J:ℤ) ≤ ⌊V.t0⌋ := Int.le_floor.mpr (by push_cast; exact p.lo)
  have b : ⌊V.t0⌋ < 2*(J:ℤ) := Int.floor_lt.mpr (by push_cast; exact (ends V).trans p.hi)
  unfold nearCut nearAxis at k
  unfold corner at c
  unfold WindowC winS
  omega

theorem exposed (e : kap d J (regionT d J V) X ≠ 0) : Exposed d J X :=
  fun _ hz => p.window (near_of_kap e hz)

theorem unique (k : nearCut d J V z) (g : t ∈ cellTime z.2) {a b k' : ℤ}
    (h : inside V (z.1.1+a*d,z.1.2+b*d) (t+k'*J)) :
    inside V z.1 t := by
  obtain ⟨hx,ht⟩ := h
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
  have l := p.first
  have r := p.second
  have m := near_axis_unwrap p.scale k.1
    (u:=z.1.1+a*d) (by simp) hx.1.1 (by omega)
  have n := near_axis_unwrap p.scale k.2.1
    (u:=z.1.2+b*d) (by simp) hx.2.1 (by omega)
  have w := p.elapsed ht
  have u : ⌊t+(k':ℝ)*J⌋ = z.2+k'*J := by
    rw [← Int.cast_natCast (R:=ℝ) J,← Int.cast_mul,Int.floor_add_intCast,
      Int.floor_eq_iff.mpr ⟨g.1,g.2⟩]
  rw [u] at w
  have v := near_axis_unwrap (p.scale.trans p.tall) k.2.2 (u:=z.2+k'*J) (by simp) w.1 w.2
  have f : k'*(J:ℤ) = 0 := by omega
  have f' : (k':ℝ)*J = 0 := by exact_mod_cast f
  rw [f',add_zero] at ht
  rw [← m,← n] at hx
  exact ⟨by simpa [Box.sites,Finset.mem_product,Finset.mem_Ico] using hx,ht⟩

theorem remote (k : nearCut d J V z) (b : ¬cm V z) (g : t ∈ cellTime z.2) :
    FH.P84A.remote d J V z.1 t := by
  apply remote_of_shifts p.toPlace
  intro a a' j h
  obtain ⟨x,f,r⟩ := p.unique k g h
  exact b ⟨x,f.trans g.2,g.1.trans_lt r⟩

end Centered


#print axioms near_of_anchor
#print axioms near_axis_unwrap
#print axioms Centered.elapsed
#print axioms Centered.window
#print axioms Centered.exposed
#print axioms Centered.unique
#print axioms Centered.remote
end FH.P84A
