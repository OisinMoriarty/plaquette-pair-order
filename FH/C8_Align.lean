/-
Construct the physical position. A single phase controls all the moving time planes, including those in the two outside rows.
-/
import FH.C8_Place
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {V' : Box} {θ : ℝ} {cp : ℕ}

def base (Q : Box) : ℤ := ⌊Q.t0 + (Q.len-Q.s)/2⌋

theorem axis_fit {x y : ℤ} {L L' : ℕ} {d K : ℝ} (hk : 1024 ≤ K)
    (hd : |(L:ℝ) - d| ≤ K) (hd' : (L':ℝ) = d) (hm : (b₀:ℤ) ∣ y - x) :
    ∃ z : ℤ, (b₀:ℤ) ∣ z ∧ (b₀:ℤ) ∣ x - (y + z) ∧
      |((y+z:ℤ):ℝ) - x| ≤ K - 256 ∧ |((y+z:ℤ):ℝ) + L' - (x + (L:ℝ))| ≤ K - 256 := by
  let a := ⌊(((L:ℝ)-d)/2)/256⌋
  let z := (b₀:ℤ)*a - (y-x)
  have h0 : y+z = x + b₀ * a := by unfold z;ring
  refine ⟨z, dvd_sub (dvd_mul_right _ _) hm,by rw [h0]; simp,?_⟩
  have b : |256 * (a:ℝ) - ((L:ℝ)-d)/2| ≤ 256 := (fl_near (show (0:ℝ)<256 by norm_num)).1
  rw [h0,hd']
  push_cast
  rw [show (b₀:ℝ) = 256 by norm_num [b₀]]
  rw [abs_le] at b hd
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem time_fit (hq : Near c Q) (hk : 1024 ≤ c.k₀) (hθ : θ ∈ Set.Ico (0:ℝ) 1)
    (ht : V.t0 = θ + base Q) (hh : V.len = Q.s) :
    |V.t0 - Q.t0| ≤ c.k₀ ∧ |V.t1 - Q.t1| ≤ c.k₀ := by
  have hx := abs_le.mp (hq.2.2.2.trans (min_le_left _ _))
  have a : (base Q:ℝ) ≤ Q.t0 + (Q.len-Q.s)/2 := Int.floor_le _
  have b : Q.t0 + (Q.len-Q.s)/2 < (base Q:ℝ) + 1 := Int.lt_floor_add_one _
  simp only [Box.t1,ht,hh,abs_le]
  constructor <;> constructor <;> linarith [hθ.1,hθ.2]

theorem align (hq : Near c Q) (hk : 5 ≤ k) (hc : 1024 ≤ c.k₀) (hr : 32 * c.k₀ ≤ Q.s / 2^k)
    (hp : b₀ ∣ cp) (hθ : θ ∈ Set.Ico (0:ℝ) 1)
    (hv : V.IsNearCube 0) (hs : V.s = Q.s)
    (hx : (cp:ℤ) ∣ V.x1 - Q.x1) (hy : (cp:ℤ) ∣ V.x2 - Q.x2) (ht : ∃ i : ℤ, V.t0 = θ + i) :
    ∃ V' z j, Place V V' z j ∧ Fit c Q V' k ∧ V'.t0 = θ + base Q := by
  have hbd : (b₀:ℤ) ∣ (cp:ℤ) := by exact_mod_cast hp
  have h1 := (sub_eq_zero.mp (abs_nonpos_iff.mp hv.2.1)).trans hs
  have h2 := (sub_eq_zero.mp (abs_nonpos_iff.mp hv.2.2.1)).trans hs
  have h3 := (sub_eq_zero.mp (abs_nonpos_iff.mp hv.2.2.2)).trans hs
  obtain ⟨x,dx,ax,lx,hx⟩ := axis_fit hc (hq.2.1.trans (min_le_left _ _)) h1 (dvd_trans hbd hx)
  obtain ⟨y,dy,ay,ly,hy⟩ := axis_fit hc (hq.2.2.1.trans (min_le_left _ _)) h2 (dvd_trans hbd hy)
  obtain ⟨i,et⟩ := ht
  let z : Site := (x,y)
  let j := base Q - i
  let V' := moved V z j
  have tr : Place V V' z j := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,dx,dy⟩,rfl⟩
  have t0 : V'.t0 = θ + base Q := by rw [tr.t0,et];unfold j;push_cast;ring
  have t' := time_fit hq hc hθ t0 h3
  refine ⟨V',z,j,tr,⟨hk,hq,tr.cube hv,hs.symm,?_,hc,ax,ay,lx,hx,ly,hy,t'.1,t'.2⟩,t0⟩
  rw [size,tr.s,hs];exact hr

theorem grain_even {x : ℤ} (hx : (b₀:ℤ) ∣ x) : Even x := by
  exact even_iff_two_dvd.mpr (dvd_trans (by norm_num [b₀] : (2:ℤ) ∣ b₀) hx)

end FH.C8
#print axioms FH.C8.align
