/-
Independent views for old flags, retained tests and the next placement.
Generalizes the P84R_02 split to overlapping reads in different lifts.
-/
import FH.P84T_Probe
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.P84R Classical Cut
open FHG (ZT)
attribute [local irreducible] FHG.cps

structure Arena where
  P : Params
  H : ℝ≥0∞
  g : ℝ
  y : FHG.Fld
  Φ : FHG.MPot
  d : ℕ
  J : ℕ
  G : FHG.Graph
  A : Fold d J G
  L : Names G
  Fl : List FHG.Flag
  cost : ℝ

namespace Arena
variable (c : Arena)

def base := probes c.A c.L c.P c.H c.Fl
def val (f : FHG.THist → ℝ≥0∞) :=
  expW c.cost * ZT c.P c.g c.y c.Φ c.d c.J c.G (fun h => c.base h * f h)
def test : Option FHG.Flag → FHG.THist → ℝ≥0∞
  | none, _ => 1
  | some e, h => probe c.A c.L c.P c.H e h
def window (x : V3) (u : ℝ) := monitor c.A c.L (fresh x u)
def localGraph (x : V3) (u : ℝ) := localG c.A (c.window x u)
def check (x : V3) (u : ℝ) (Q : Box) := gate c.P c.H actual (c.localGraph x u) Q
def total (e : Option FHG.Flag) := c.val (c.test e)
def single (e : Option FHG.Flag) (x : V3) (u : ℝ) (Q : Box) :=
  c.val fun h => c.test e h * c.check x u Q h
def placed (x : V3) (u : ℝ) (v : V3) := c.check x u (FHG.cand fixedPhase x u v)
def prevalence (x : V3) (u : ℝ) (h : FHG.THist) :=
  placeE (1/8) u fun v => c.placed x u v h

theorem base_meas : TM c.d c.J c.G c.base := probes_meas c.A c.L c.P c.H c.Fl

theorem test_meas (e : Option FHG.Flag) : TM c.d c.J c.G (c.test e) := by
  cases e with
  | none => exact fun _ _ _ => measurable_const (a:=1)
  | some F => exact probe_meas c.A c.L c.P c.H F

theorem placed_meas (x u) : TJ c.d c.J c.G (c.placed x u) :=
  fun w _ ev => joint_side (K.rkK_M b₀) _ _ _ _ w _ _ ev _ _ _

theorem test_le (e : Option FHG.Flag) (h) : c.test e h ≤ 1 := by
  cases e with
  | none => exact le_rfl
  | some F => exact probe_le

theorem fresh_eq (x u h) :
    c.test (some (fresh x u)) h = if c.prevalence x u h < 1/2 then 1 else 0 := by
  let y : Context := ⟨c.P,c.H,c.g,c.y,c.Φ,c.d,c.J,c.G,c.localGraph x u,fixed,[],c.cost⟩
  exact y.fresh_eq x u h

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

theorem val_add (m : K.PMeas c.Φ) {f : FHG.THist → ℝ≥0∞}
    (h : TM c.d c.J c.G f) (b : FHG.THist → ℝ≥0∞) :
    c.val (fun z => f z + b z) = c.val f + c.val b := by
  simp only [val,mul_add]
  rw [ZT_add m ((c.base_meas).mul h),mul_add]

theorem val_scale (A : ℝ≥0∞) (ha : A ≠ ⊤) (f : FHG.THist → ℝ≥0∞) :
    c.val (fun z => A * f z) = A * c.val f := by
  unfold val
  simp only [mul_left_comm (c.base _) A]
  rw [ZT_scale _ ha,mul_left_comm _ A]

theorem single_mean (m : K.PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) :
    c.val (fun h => c.test e h * c.prevalence x u h) =
      placeE (1/8) u fun v => c.single e x u (FHG.cand fixedPhase x u v) := by
  have b : ∀ h, c.base h ≠ ⊤ := fun h => ne_top_of_le_ne_top ENNReal.one_ne_top
    probes_le
  have t : ∀ h, c.test e h ≠ ⊤ :=
    fun h => ne_top_of_le_ne_top ENNReal.one_ne_top (c.test_le e h)
  have W := ((c.placed_meas x u).left (c.test_meas e)).left (c.base_meas)
  unfold single val prevalence
  rw [place_scale _ (show expW c.cost ≠ ⊤ from ENNReal.ofReal_ne_top)]
  simp only [← place_scale _ (t _),← place_scale _ (b _)]
  rw [ZT_place m W hu]
  rfl

theorem split (m : K.PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) :
    c.total e ≤ c.total (some (fresh x u)) +
      2 * placeE (1/8) u (fun v => c.single e x u (FHG.cand fixedPhase x u v)) := by
  refine (c.val_mono (c.cover e x u)).trans_eq ?_
  rw [c.val_add m (c.test_meas _),c.val_scale 2 (by norm_num),c.single_mean m e x hu]
  rfl

theorem step (m : K.PMeas c.Φ) (e : Option FHG.Flag)
    (x : V3) {u : ℝ} (hu : 0 < u) {C : ℝ≥0∞}
    (h : ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
      c.single e x u (FHG.cand fixedPhase x u v) ≤ C) :
    c.total e ≤ c.total (some (fresh x u)) + 2*C := by
  refine (c.split m e x hu).trans (add_le_add le_rfl (mul_le_mul_left' ?_ _))
  exact (mul_le_mul_left' (lintegral_mono_ae h) _).trans_eq
    (placeE_const (κ:=1/8) (u:=u) (by positivity) C)

#print axioms base_meas
#print axioms test_meas
#print axioms placed_meas
#print axioms fresh_eq
#print axioms cover
#print axioms single_mean
#print axioms split
#print axioms step
end Arena
end P84T
