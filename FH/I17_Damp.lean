/- A penalty on all free events in selected space-time slabs. -/
import FH.I17_Region
import FH.SH_YMoments
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {P : Params} {p M V : ℝ} {y : Ev} {ℓ : List Ev}

def point (e : Ev) : V3 := ((anchor e.2).1,(anchor e.2).2,e.1)

def hit (A : Set V3) (e : Ev) : ℝ := if point e ∈ A then 1 else 0

def number (A : Set V3) (ℓ : List Ev) : ℝ := (ℓ.map (hit A)).sum

def damp (P : Params) (G : Graph) (b : Fin 3 → ℝ) (A : Set V3) (p M : ℝ) : Tilt G :=
  ⟨fun y => mvE b y.2 - M * hit A y,displacement G b,
    fun Q a l => b 2 * (occupation Q a l - P.ν * Q.vol) + p * inVol A Q⟩

theorem point_mem (hy : y.2.ok Q.sites) (ht : Q.t0 < y.1) (hu : y.1 < Q.t1) :
    point y ∈ region Q := by
  rw [region_iff]
  refine ⟨?_,ht.le,hu⟩
  have he : project (point y) = anchor y.2 := by
    unfold project point
    dsimp only
    rw [Int.floor_intCast_add,Int.floor_intCast_add]
    norm_num
  exact he.symm ▸ anchor_in hy

theorem hit_nn (A : Set V3) (y : Ev) : 0 ≤ hit A y := by
  unfold hit;split <;> simp

theorem number_nn (A : Set V3) (ℓ : List Ev) : 0 ≤ number A ℓ := by
  exact List.sum_nonneg fun v hv => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
    exact hit_nn A y

theorem damp_add (h : MeasurableSet A) : AddVert (damp P G b A p M) := by
  intro ι I B Q S lam ℓ L u v D a
  simp only [damp]
  rw [Finset.sum_add_distrib,← Finset.mul_sum _ _ p,inside_division h D]
  exact congrArg (· + p * inVol A Q) (fixed_add P G b D a)

theorem hit_meas (h : MeasurableSet A) (e : FreeEvent) :
    Measurable fun t => hit A (t,e) := by
  have a : Measurable fun t => point (t,e) := by
    simp only [point]
    fun_prop
  exact Measurable.ite (a h) measurable_const measurable_const

theorem damp_meas (h : MeasurableSet A) : IsMeas (damp P G b A p M) where
  mv e := by
    simp only [damp]
    exact measurable_const.sub (measurable_const.mul (hit_meas h e))
  vert Q lam n ev := ((fixed_meas P G b).vert Q lam n ev).add measurable_const

theorem damp_flat (h : Disjoint (region Q) A) : Flat P (damp P G b A p M) Q b where
  mv y hl hu he := by simp [damp,hit,Set.disjoint_left.mp h (point_mem he hl hu)]
  edge _ _ := rfl
  vert u l := by simp [damp,inVol,Set.disjoint_iff_inter_eq_empty.mp h]

theorem damp_change (P : Params) (G : Graph) (b : Fin 3 → ℝ) (A : Set V3) (p M : ℝ)
    (Q : Box) (lam : Record) (ℓ : List Ev) :
    change P (damp P G b A p M) b Q lam ℓ =
      p * inVol A Q - M * number A ℓ := by
  have he : aggregate Q G (damp P G b A p M).edge = edgeX Q 1 G (fun _ => b) := rfl
  rw [change,he,sub_self,zero_add]
  unfold work damp number
  dsimp only
  simp only [sub_right_comm,sub_self,zero_sub,← neg_mul,List.sum_map_mul_left]
  ring

#print axioms damp_change
end FH.I17
