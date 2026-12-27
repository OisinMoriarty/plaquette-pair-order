/-
A frozen temporal tile contains a translated checkerboard on a square of the next smaller dyadic mesh.
-/
import FH.DT_Energy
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

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

def patch (i : ℕ) : Finset Site :=
  Finset.Ico 0 ((2:ℤ)^i) ×ˢ Finset.Ico 0 ((2:ℤ)^i)

def localWord (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (v : Grid m L) : Word :=
  fun x => h.word m (time m L t v.2.val) (origin (v.1 + coord m x))

def chip (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) (h : THist) (v : Grid m L) : ℝ :=
  if frozen (patch i) (localWord m L t h v) then 1 else 0
def ice (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) (h : THist) : ℝ :=
  ∑ v, chip m L t i h v

theorem chip_nn (v : Grid m L) : 0 ≤ chip m L t i h v := by unfold chip; split <;> exact by norm_num
theorem ice_nn (h : THist) : 0 ≤ ice m L t i h := Finset.sum_nonneg fun v _ => chip_nn v

theorem local_eq (p : t ∈ Set.Ico 0 (dt m L)) (hk : k < L) (h : THist) (z x y : Site) :
    localWord m L t h (point m L x k) y = cutWord m (z,time m L t k) h (x+y) := by
  have e : coord m x + coord m y = coord m (x+y) := by simp [coord]
  rw [localWord,point,cutWord,at_time p hk]
  simp only [ZMod.val_natCast_of_lt hk,e,origin_coord]
  rfl

theorem width_dyadic (hd : b₀ ∣ m) (lv : Level m L j (N+1)) (ha : a < 2^j) :
    (2:ℤ)^N ≤ width m j a := by
  suffices (2:ℝ)^N ≤ width m j a by exact_mod_cast this
  have s := lv.small
  rw [pow_succ] at s
  exact le_trans (by linarith) (width_ge hd lv.width ha)

theorem local_frozen (hd : b₀ ∣ m) (lv : Level m L j (N+1)) (ha : a < 2^j) (hb : b < 2^j)
    (tf : f.temporal = true) (p : t ∈ Set.Ico 0 (dt m L)) (hk : k < L)
    (a0 : frozen ((Tile.mk f j a b).sites (cutBox m hm (z,time m L t k)))
      (cutRec m (z,time m L t k) h).whi) :
    frozen (patch N) (localWord m L t h (point m L (corner m j a b z) k)) := by
  rw [time_sites hd ha hb tf] at a0
  let u := corner m j a b z
  have r (x : Site) (hx : x ∈ patch N) : u+x ∈ rect m j a b z := by
    have ax := width_dyadic hd lv ha
    have bx := width_dyadic hd lv hb
    simp only [rect,patch,u,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add] at *
    omega
  constructor
  · intro x hx
    rw [local_eq p hk h z]
    exact a0.1 _ (r x hx)
  · intro x hx y hy d
    rw [local_eq p hk h z,local_eq p hk h z]
    apply a0.2 _ (r x hx) _ (r y hy)
    simpa [adjacent] using d

theorem frozen_sample (hd : b₀ ∣ m) (lv : Level m L j (N+1))
    (p : t ∈ Set.Ico 0 (dt m L)) (h : THist) (hm : 0 < m) (z : Site)
    {T : Tile} (ht : T ∈ tilesAt j) (tf : T.f.temporal = true) :
    ∑ q ∈ offsets m L, (if frozen (T.sites (cutBox m hm (sampling m L z t q)))
          (cutRec m (sampling m L z t q) h).whi then (rj m j)^3 else 0) ≤
      (rj m j)^3 * ice m L t N h := by
  obtain ⟨f,j',a,b⟩ := T
  obtain ⟨e,ha,hb⟩ := mem_tilesAt_D.1 ht
  change j' = j at e
  subst j'
  have r : 0 < rj m j := by linarith [lv.width]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (embed_le (corner m j a b z) 0 (f:=chip m L t N h) chip_nn) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  split
  · next b0 =>
    have k := Finset.mem_range.1 (Finset.mem_product.1 (Finset.mem_product.1 hq).2).2
    have v := local_frozen hd lv ha hb tf p k b0
    rw [shift_corner] at v
    rw [chip,embed,Nat.add_zero,if_pos v,mul_one]
  · exact mul_nonneg (by positivity) (chip_nn _)
end Net
end FH.DT
#print axioms FH.DT.Net.frozen_sample

