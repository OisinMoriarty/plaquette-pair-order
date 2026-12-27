/-
On the actual mesh, bounded box-current gauges imply the flux estimate for each translated face orientation.
-/
import FH.DT_Offsets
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

def Packed (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (N : ℕ)
    (U : ℕ → ℝ) : Prop :=
  ∀ i ≤ N, 0 ≤ U i ∧
    Pack (d m L true) (d m L false) (vert m L) (stream m L t h true) (2^i) (U i) ∧
    Pack (d m L true) (d m L false) (vert m L) (stream m L t h false) (2^i) (U i) ∧
    Pack (d m L true) (d m L false) (vert m L) (standing P m L t h) (2^i) (U i)

def side (m L : ℕ) (t : ℝ) (h : THist) (j N a : ℕ) (p : Bool) :=
  band (d m L (!p)) (width m j a) (band (vert m L) (2^N) (stream m L t h p))
def endwall (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (h : THist) (j a b : ℕ) :=
  band (d m L true) (width m j a) (band (d m L false) (width m j b) (standing P m L t h))

theorem side_bound (hd : b₀ ∣ m) (lv : Level m L j N) (ha : a < 2^j)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) (dir : Bool) :
    rj m j * gauge (side m L t h j N a dir) ((rj m j)^2) ≤ 312*total U (N+1) := by
  have h2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd (NeZero.pos _) hd)
  have c := continuity h2 reg p ht P
  have w := width_le hd lv.width ha
  have z : ((2^N:ℕ):ℝ) ≤ 2*rj m j := by push_cast; linarith [lv.small,lv.width]
  cases dir
  · have q : Closed (d m L false) (d m L true) (vert m L)
        (stream m L t h false) (stream m L t h true) (standing P m L t h) := by
      unfold Closed at c ⊢
      rw [c]
      abel
    refine Mesh.trace_level q w z lv.small lv.big (fun i hi => ?_)
    obtain ⟨u,f,g,h⟩ := pk i hi
    exact ⟨u,g.ab,f.ab,h.ab⟩
  · exact Mesh.trace_level c w z lv.small lv.big pk

theorem end_bound (hd : b₀ ∣ m) (lv : Level m L j N) (ha : a < 2^j) (hb : b < 2^j)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) :
    rj m j * gauge (endwall P m L t h j a b) ((rj m j)^2) ≤ 312*total U (N+1) := by
  have h2 : 2 ≤ m := le_trans (by norm_num [b₀]) (Nat.le_of_dvd (NeZero.pos _) hd)
  have c := continuity h2 reg p ht P
  have q : Closed (vert m L) (d m L true) (d m L false)
      (standing P m L t h) (stream m L t h true) (stream m L t h false) := by
    unfold Closed at c ⊢
    rw [c]
    abel
  refine Mesh.trace_level q (width_le hd lv.width ha) (width_le hd lv.width hb)
    lv.small lv.big (fun i hi => ?_)
  obtain ⟨u,f,g,h⟩ := pk i hi
  exact ⟨u,h.bc.ab,f.bc.ab,g.bc.ab⟩

def sampling (m L : ℕ) (z : Site) (t : ℝ) (q : Idx) :=
  (shifted z q.1 q.2.1,time m L t q.2.2)

def signal (P : Params) (m L : ℕ) (hm : 0 < m) (z : Site) (t : ℝ) (h : THist)
    (T : Tile) (q : Idx) :=
  let y := sampling m L z t q
  flux P (cutBox m hm y) (cutRec m y h) T

theorem panel (hd : b₀ ∣ m) (lv : Level m L j N) (ha : a < 2^j) (hb : b < 2^j)
    (reg : RegT m (0,0) h) (p : t ∈ Set.Ico 0 (dt m L)) (ht : Clear m L t h)
    (pk : Packed P m L t h N U) (hm : 0 < m) (z : Site) (f : Face) :
    ∃ (F : Grid m L → ℝ) (o : Site) (l : ℕ),
      rj m j*gauge F ((rj m j)^2) ≤ 312*total U (N+1) ∧
      ∀ q ∈ offsets m L, |signal P m L hm z t h ⟨f,j,a,b⟩ q| = |F (embed m L o l q)| := by
  by_cases tf : f.temporal = true
  · refine ⟨endwall P m L t h j a b,corner m j a b z,0,
      end_bound hd lv ha hb reg p ht pk,fun q hq => ?_⟩
    have hk := (Finset.mem_product.1 (Finset.mem_product.1 hq).2).2
    rw [Finset.mem_range] at hk
    unfold signal sampling endwall embed
    dsimp only
    rw [time_flux hd ha hb tf p hk,shift_corner,Nat.add_zero]
  obtain ⟨d,u,rfl⟩ : ∃ d u, f = face d u := by
    cases f
    all_goals first
      | exact ⟨true,true,rfl⟩
      | exact ⟨true,false,rfl⟩
      | exact ⟨false,true,rfl⟩
      | exact ⟨false,false,rfl⟩
      | contradiction
  refine ⟨side m L t h j N a d,beginAt m j a z d,b*2^N,side_bound hd lv ha reg p ht pk d,
    fun q hq => ?_⟩
  unfold signal sampling side embed
  dsimp only
  rw [space_flux hd lv.steps ha hb reg hm,shift_begin]
end Net
end FH.DT
#print axioms FH.DT.Net.panel

