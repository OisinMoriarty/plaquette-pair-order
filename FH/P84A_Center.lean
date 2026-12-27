/-
A rectangular fundamental domain with the cut at least a quarter of a period from its lower faces.
-/
import FH.P84A_TrialRead
import FH.P84A_Charge
import FH.DT_Share
import FH.RF_Geometry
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

structure Centered (d J : ℕ) (V : Box) : Prop extends Place d J V where
  scale : 8 ≤ d
  tall : d ≤ J
  first : 4 * V.L1 ≤ d
  second : 4 * V.L2 ≤ d
  length : 4 * V.len ≤ (d:ℝ)
  corner_in : corner V ∈ V.sites

def originT (d J : ℕ) (V : Box) : Cell :=
  ((V.x1 - (d:ℤ)/4,V.x2 - (d:ℤ)/4),⌊V.t0⌋ - (J:ℤ)/4)

def regionT (d J : ℕ) (V : Box) : Finset Cell :=
  bxS d (originT d J V).1 ×ˢ Finset.Ico (originT d J V).2 ((originT d J V).2+J)

def reducedC (d J : ℕ) (z : Cell) : Cell := (redT d z.1,z.2 % J)

def WindowC (d J : ℕ) (z : Cell) :=
  winS d z.1 ∧ -(2:ℤ)*J ≤ z.2 ∧ z.2 < 3*J

def Exposed (d J : ℕ) (X : Finset Cell) := ∀ z ∈ X, WindowC d J z

theorem WindowC.time (h : WindowC d J z) (q : t ∈ cellTime z.2) : covered J t := by
  have a : -(2:ℝ)*J ≤ z.2 := by exact_mod_cast h.2.1
  have b : (z.2:ℝ)+1 ≤ 3*J := by exact_mod_cast (show z.2+1 ≤ 3*(J:ℤ) by have := h.2.2; omega)
  exact ⟨a.trans q.1,q.2.trans_le b⟩

theorem region_sum (p : Place d J V) (g : Cell → ℝ) :
    ∑ z ∈ regionT d J V, g (reducedC d J z) = ∑ z ∈ tcells d J, g z := by
  let u := originT d J V
  let inv := fun z : Cell => (lf d u.1 z.1,liftZ J u.2 z.2)
  have lz := lfZ p.hJ u.2
  have h := p.hJ
  refine Finset.sum_nbij' (reducedC d J) inv (fun z hz => ?_) (fun z hz => ?_)
    (fun z hz => ?_) (fun z hz => ?_) fun _ _ => rfl
  · exact Finset.mem_product.mpr ⟨red_bx p.pos _,Finset.mem_Ico.mpr
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩⟩
  · exact Finset.mem_product.mpr ⟨lf_mem p.pos _,Finset.mem_Ico.mpr ⟨(lz _).1,(lz _).2.1⟩⟩
  · obtain ⟨hx,ht⟩ := Finset.mem_product.mp hz
    refine Prod.ext ((lf_eq p.pos hx).2 (red_red z.1))
      (uniqZ p.hJ ⟨(lz _).1,(lz _).2.1⟩ (Finset.mem_Ico.mp ht) ?_)
    rw [(lz _).2.2]
    simp [reducedC]
  · obtain ⟨hx,ht⟩ := Finset.mem_product.mp hz
    have k : z.2 % J = z.2 := Int.emod_eq_of_lt (Finset.mem_Ico.mp ht).1 (Finset.mem_Ico.mp ht).2
    exact Prod.ext ((red_lf p.pos z.1).trans (bx_red hx)) ((lz _).2.2.trans k)

def toCenter (d J : ℕ) (z : Cell) : Offset :=
  (-(z.1.1/(d:ℤ)),-(z.1.2/(d:ℤ)),-(z.2/(J:ℤ)))

theorem center_cell (d J : ℕ) (z : Cell) :
    shC (spaceT d (toCenter d J z)) (clockT J (toCenter d J z)) z = reducedC d J z := by
  have r (x m : ℤ) : x + -(x/m)*m = x % m := by
    rw [neg_mul,mul_comm (_ / _)]
    linarith [Int.emod_add_mul_ediv x m]
  exact Prod.ext (Prod.ext (r _ _) (r _ _)) (r _ _)

theorem reducedC_in (hd : 0 < d) (hJ : 0 < J) (z : Cell) :
    reducedC d J z ∈ tcells d J :=
  Finset.mem_product.mpr ⟨red_bx hd _,Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩⟩

theorem exposed_base (k : kap d J (tcells d J) X ≠ 0) : Exposed d J X := by
  obtain ⟨m,u,hu,hx⟩ := kap_mem k
  have b := mem_tc u |>.mp hu
  intro z hz
  have t := dist_le hx hz
  unfold cdist at t
  unfold WindowC winS
  omega


#print axioms WindowC.time
#print axioms region_sum
#print axioms center_cell
#print axioms reducedC_in
#print axioms exposed_base
end FH.P84A
