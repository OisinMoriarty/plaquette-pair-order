/-
Summing the individual moves through an exact spatial rectangle on the lattice of grid currents.
-/
import FH.DT_Spatial
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

theorem at_panel (p : Bool) (m L j a b s k i l : ℕ) (z : Site) (t : ℝ) (e : TE) :
    arrival m L t p e = point m L (beginAt m j a z p) (k+b*s) +
        i • d m L (!p) + l • vert m L ↔
    passage m p (src e) z ∧ (tan p (src e):ZMod m) = ((tan p z+start m j a:ℤ):ZMod m) + i ∧
      slot m L t e.1 = ((k+b*s:ℕ):ZMod L)+l := by
  cases p <;> simp [arrival,point,beginAt,d,dir,vert,nbr,coord,passage,tan,perp,
    Prod.smul_mk,nsmul_eq_mul] <;> tauto

theorem entry_sum (hd : b₀ ∣ m) (v : 2^j*s=L) (ha : a < 2^j) (hb : b < 2^j)
    (hm : 0 < m) (k : ℕ) (z : Site) (t : ℝ) (p : Bool) (e : TE) :
    (∑ i ∈ Finset.range (width m j a), ∑ l ∈ Finset.range s,
      (atom m L t p (point m L (beginAt m j a z p) (k+b*s) + i • d m L (!p) +
        l • vert m L) e:ℝ)) =
      (entry m hm (z,time m L t k) j a b p e:ℝ) := by
  unfold atom entry
  simp only [at_panel,Int.cast_ite,Int.cast_zero,ite_and,Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  simp only [time_scan v hb k hm z,side_scan hd ha (tan p (src e)) (tan p z),span]
  split_ifs <;> rfl

theorem band_sum (hd : b₀ ∣ m) (v : 2^j*s=L) (ha : a < 2^j) (hb : b < 2^j)
    (hm : 0 < m) (k : ℕ) (z : Site) (t : ℝ) (p : Bool) (h : THist) :
    band (d m L (!p)) (width m j a) (band (vert m L) s (stream m L t h p))
      (point m L (beginAt m j a z p) (k+b*s)) =
      ((h.2.map (entry m hm (z,time m L t k) j a b p)).sum : ℤ) := by
  have e (x : Grid m L) : stream m L t h p x = wsum h.2 (fun e => (atom m L t p x e:ℝ)) := by
    rw [stream,Int.cast_list_sum,List.map_map]
    rfl
  simp only [band,Finset.sum_apply,shift,e,wsum_idx,entry_sum hd v ha hb hm k z t p]
  rw [Int.cast_list_sum,List.map_map]
  rfl

theorem side_total (reg : RegT m (0,0) h) (hm : 0 < m) (y : Site × ℝ) (j a b : ℕ)
    (p upper : Bool) :
    sumDn (onTile (cutBox m hm y) (cutRec m y h) ⟨face p upper,j,a,b⟩) =
      let w := (h.2.map (entry m hm y j a b p)).sum
      if upper then -w else w := by
  rw [onTile,cutRec,sumDn_flat]
  change (h.2.map (sideAct m hm y j a b p upper)).sum = _
  rw [List.map_congr_left (fun e he => side_rule m hm y j a b p upper e (reg.mv e he))]
  cases upper
  · rfl
  · simp only [if_true]
    generalize h.2 = l
    induction l with
    | nil => simp
    | cons e l ih => simp only [List.map_cons,List.sum_cons,ih]; ring

theorem space_flux (hd : b₀ ∣ m) (v : 2^j*s=L) (ha : a < 2^j) (hb : b < 2^j)
    (reg : RegT m (0,0) h) (hm : 0 < m) (k : ℕ) (z : Site) (t : ℝ) (P : Params)
    (p upper : Bool) :
    let y := (z,time m L t k)
    |flux P (cutBox m hm y) (cutRec m y h) ⟨face p upper,j,a,b⟩| =
    |band (d m L (!p)) (width m j a) (band (vert m L) s (stream m L t h p))
      (point m L (beginAt m j a z p) (k+b*s))| := by
  dsimp only
  rw [band_sum hd v ha hb hm]
  have r := side_total reg hm (z,time m L t k) j a b p upper
  cases p <;> cases upper <;> simp only [face,if_true,Bool.false_eq_true,if_false] at r ⊢ <;>
    simp [flux,r]

end Net
end FH.DT
#print axioms FH.DT.Net.space_flux

