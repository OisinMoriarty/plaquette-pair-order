/-
A temporal tile is exactly a rectangle of the occupancy component, with the same lift, including the lattice offset.
-/
import FH.DT_ClockGrid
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

def point (m L : ℕ) (z : Site) (k : ℕ) : Grid m L := (coord m z,k)
def corner (m j a b : ℕ) (z : Site) : Site :=
  (z.1+start m j a,z.2+start m j b)
def rect (m j a b : ℕ) (z : Site) : Finset Site :=
  let u := corner m j a b z
  Finset.Ico u.1 (u.1+width m j a) ×ˢ Finset.Ico u.2 (u.2+width m j b)

theorem time_sites (hd : b₀ ∣ m) (ha : a < 2^j) (hb : b < 2^j) (tf : f.temporal = true) :
    (Tile.mk f j a b).sites (cutBox m hm (z,t)) = rect m j a b z := by
  have p := start_range hd ha
  have q := start_range hd hb
  ext x
  have u : ((x.1:ℝ),(x.2:ℝ)) ∈ (Tile.mk f j a b).region (cutBox m hm (z,t)) ↔
      x ∈ rect m j a b z := by
    have g : (Tile.mk f j a b).region (cutBox m hm (z,t)) =
        Set.Ico (xp m z.1 j a:ℝ) (xp m z.1 j (a+1)) ×ˢ Set.Ico (xp m z.2 j b:ℝ) (xp m z.2 j (b+1)) := by
      cases f <;> first | rfl | cases tf
    rw [g,Set.mem_prod,xmem hd,xmem hd]
    simp [rect,corner]
  rw [Tile.sites,Finset.mem_filter,u,cut_sites,mem_bxS]
  simp only [rect,corner,Finset.mem_product,Finset.mem_Ico]
  omega

theorem at_time (a : t ∈ Set.Ico 0 (dt m L)) (hk : k < L) :
    liftR m 0 (time m L t k) = time m L t k := by
  obtain ⟨x,y⟩ := in_time a hk
  have pos : (0:ℝ) < m := by linarith
  rw [liftR,sub_zero,Int.floor_eq_zero_iff.2 ⟨div_nonneg x pos.le,(div_lt_one pos).2 y⟩]
  simp

theorem pulse (p : t ∈ Set.Ico 0 (dt m L)) (hk : k < L) (P : Params) (h : THist)
    (z x : Site) (i l : ℕ) :
    standing P m L t h (point m L x k + i • d m L true + l • d m L false) =
    ((cutWord m (z,time m L t k) h (x.1+i,x.2+l)).n:ℝ) - P.ν := by
  have e : point m L x k + i • d m L true + l • d m L false =
      point m L (x.1+i,x.2+l) k := by
    simp [point,d,coord,dir,Prod.smul_mk,nsmul_eq_mul]
  rw [e,standing,point,cutWord,at_time p hk]
  simp only [origin_coord,ZMod.val_natCast_of_lt hk]
  rfl

theorem sum_rect (m j a b : ℕ) (z : Site) (F : Site → ℝ) :
    ∑ x ∈ rect m j a b z, F x =
    ∑ i ∈ Finset.range (width m j a), ∑ l ∈ Finset.range (width m j b),
      F ((corner m j a b z).1+i,(corner m j a b z).2+l) := by
  unfold rect
  dsimp only
  rw [Finset.sum_product,row_sum]
  exact Finset.sum_congr rfl fun i _ => row_sum _ _ _

theorem time_flux (hd : b₀ ∣ m) (ha : a < 2^j) (hb : b < 2^j) (tf : f.temporal = true)
    (p : t ∈ Set.Ico 0 (dt m L)) (hk : k < L) (P : Params) (h : THist) (z : Site) :
    let y := (z,time m L t k)
    |flux P (cutBox m hm y) (cutRec m y h) ⟨f,j,a,b⟩| =
    |band (d m L true) (width m j a) (band (d m L false) (width m j b)
      (standing P m L t h)) (point m L (corner m j a b z) k)| := by
  dsimp only
  let y := (z,time m L t k)
  let R := rect m j a b z
  let w := cutWord m y h
  have e : band (d m L true) (width m j a) (band (d m L false) (width m j b)
      (standing P m L t h)) (point m L (corner m j a b z) k) =
      (count R w:ℝ)-P.ν*R.card := by
    simp only [band,Finset.sum_apply,shift,pulse p hk P h z]
    rw [← sum_rect m j a b z (fun x => ((w x).n:ℝ) - P.ν)]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,count,Int.cast_sum,
      mul_comm P.ν]
  rw [e]
  unfold flux
  rw [no_time_act tf]
  cases f <;> try contradiction
  all_goals
    simp only [sumDn,List.map_nil,List.sum_nil,Int.cast_zero,sub_zero,abs_neg,NP,
      time_sites hd ha hb tf]
    rfl
end Net
end FH.DT
#print axioms FH.DT.Net.time_flux

