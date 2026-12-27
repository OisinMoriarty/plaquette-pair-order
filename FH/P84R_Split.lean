/-
A fresh deterministic failure gives the next state. The other branch
is twice a single admission average, with the old test still in place.
-/
import FH.P84R_Mean
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
open FH.T (pull)
open FHG (ZT)

def expW (s : ℝ) := ENNReal.ofReal (Real.exp s)
def fixedPhase : Phase := ⟨(0,0),false,false,false⟩
def fresh (x : V3) (u : ℝ) : FHG.Flag :=
  ⟨x,u,0,.half,false,fun ph => if ph = fixedPhase then 1 else 0⟩

theorem fresh_law (x : V3) (u : ℝ) : ∑' ph,(fresh x u).law ph = 1 := by
  simp [fresh]

structure Context where
  P : Params
  H : ℝ≥0∞
  g : ℝ
  y : FHG.Fld
  Φ : FHG.MPot
  d : ℕ
  J : ℕ
  G : FHG.Graph
  A : FHG.Graph
  rk : RankRule
  Fl : List FHG.Flag
  cost : ℝ

namespace Context
variable (c : Context)

def base := flags c.P c.H (pull c.rk) c.A c.Fl
def val (f : FHG.THist → ℝ≥0∞) :=
  expW c.cost * ZT c.P c.g c.y c.Φ c.d c.J c.G (fun h => c.base h * f h)
def test : Option FHG.Flag → FHG.THist → ℝ≥0∞
  | none, _ => 1
  | some e, h => e.probR c.P c.H (recordAt h (pull c.rk) c.A)
def check (Q : Box) := gate c.P c.H (pull c.rk) c.A Q
def total (e : Option FHG.Flag) := c.val (c.test e)
def single (e : Option FHG.Flag) (Q : Box) :=
  c.val fun h => c.test e h * c.check Q h
def placed (x : V3) (u : ℝ) (v : V3) := c.check (FHG.cand fixedPhase x u v)
def prevalence (x : V3) (u : ℝ) (h : FHG.THist) :=
  placeE (1/8) u fun v => c.placed x u v h

theorem base_meas (a : RkM c.rk) : TM c.d c.J c.G c.base :=
  fun w _ ev => flags_meas a _ _ _ _ w _ _ ev _

theorem test_meas (a : RkM c.rk) (e : Option FHG.Flag) : TM c.d c.J c.G (c.test e) := by
  cases e with
  | none => exact fun _ _ _ => measurable_const (a:=1)
  | some F => exact fun w _ ev => flag_meas a _ _ _ _ w _ _ ev F

theorem placed_meas (a : RkM c.rk) (x u) : TJ c.d c.J c.G (c.placed x u) :=
  fun w _ ev => joint_side a _ _ _ _ w _ _ ev _ _ _

theorem test_le (e : Option FHG.Flag) (h) : c.test e h ≤ 1 := by
  cases e with
  | none => exact le_rfl
  | some F => exact flag_le F _ _ _

theorem fresh_eq (x u h) :
    c.test (some (fresh x u)) h = if c.prevalence x u h < 1/2 then 1 else 0 := by
  simp only [test,FHG.Flag.probR,FHG.Flag.padmR,FHG.Flag.avg,fresh]
  rw [tsum_eq_single fixedPhase]
  · simp [prevalence,placed,check,gate]
    rfl
  intro p hp
  simp [hp]

theorem cover (e : Option FHG.Flag) (x u h) :
    c.test e h ≤ c.test (some (fresh x u)) h + 2*(c.test e h * c.prevalence x u h) := by
  by_cases y : c.prevalence x u h < 1/2
  · rw [c.fresh_eq,if_pos y]
    exact le_add_right (c.test_le e h)
  have a : 1 ≤ c.prevalence x u h*2 :=
    (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp (le_of_not_gt y)
  have z := mul_le_mul_left' a (c.test e h)
  rw [mul_one,← mul_assoc,mul_comm _ 2] at z
  exact le_add_left z

theorem val_mono {f b : FHG.THist → ℝ≥0∞} (h : ∀ z, f z ≤ b z) :
    c.val f ≤ c.val b :=
  mul_le_mul_left' (ZT_mono fun z => mul_le_mul_left' (h z) _) _

theorem val_add (a : RkM c.rk) (m : PMeas c.Φ) {f : FHG.THist → ℝ≥0∞}
    (h : TM c.d c.J c.G f) (b : FHG.THist → ℝ≥0∞) :
    c.val (fun z => f z + b z) = c.val f + c.val b := by
  simp only [val,mul_add]
  rw [ZT_add m ((c.base_meas a).mul h),mul_add]

theorem val_scale (A : ℝ≥0∞) (ha : A ≠ ⊤) (f : FHG.THist → ℝ≥0∞) :
    c.val (fun z => A * f z) = A * c.val f := by
  unfold val
  simp only [mul_left_comm (c.base _) A]
  rw [ZT_scale _ ha,mul_left_comm _ A]

end Context

theorem place_scale (a : ℝ≥0∞) (ha : a ≠ ⊤) (u : ℝ) (f : V3 → ℝ≥0∞) :
    placeE (1/8) u (fun v => a*f v) = a*placeE (1/8) u f := by
  unfold placeE
  rw [lintegral_const_mul' _ _ ha,mul_left_comm]

namespace Context
variable (c : Context)
theorem single_mean (a : RkM c.rk) (m : PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) :
    c.val (fun h => c.test e h * c.prevalence x u h) =
      placeE (1/8) u fun v => c.single e (FHG.cand fixedPhase x u v) := by
  have b : ∀ h, c.base h ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top
    (flags_le _ _ _ _ _ h)
  have t : ∀ h, c.test e h ≠ ⊤ :=
    fun h => ne_top_of_le_ne_top ENNReal.one_ne_top (c.test_le e h)
  have W := ((c.placed_meas a x u).left (c.test_meas a e)).left (c.base_meas a)
  unfold single val prevalence
  rw [place_scale _ (show expW c.cost ≠ ⊤ from ENNReal.ofReal_ne_top)]
  simp only [← place_scale _ (t _),← place_scale _ (b _)]
  rw [ZT_place m W hu]
  rfl

theorem split (a : RkM c.rk) (m : PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) :
    c.total e ≤ c.total (some (fresh x u)) +
      2 * placeE (1/8) u (fun v => c.single e (FHG.cand fixedPhase x u v)) := by
  refine (c.val_mono (c.cover e x u)).trans_eq ?_
  rw [c.val_add a m (c.test_meas a _),c.val_scale 2 (by norm_num),c.single_mean a m e x hu]
  rfl

theorem step (a : RkM c.rk) (m : PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) {C : ℝ≥0∞}
    (h : ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
      c.single e (FHG.cand fixedPhase x u v) ≤ C) :
    c.total e ≤ c.total (some (fresh x u)) + 2*C := by
  refine (c.split a m e x hu).trans (add_le_add le_rfl (mul_le_mul_left' ?_ _))
  exact (mul_le_mul_left' (lintegral_mono_ae h) _).trans_eq
    (placeE_const (κ:=1/8) (u:=u) (by positivity) C)

#print axioms cover
#print axioms single_mean
#print axioms split
#print axioms step
end Context
end FH.P84R
