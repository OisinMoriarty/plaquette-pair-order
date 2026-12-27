/-
FH.R8_Cst. Simultaneously admissible C.4 and separated local constants
for the same complete class of parameters. K is fixed by each member
of that class in the order of item 3, prior to the choice of ϱ.
-/
import FH.CN_OutB
import FH.R5_Item3
open MeasureTheory Filter Topology
noncomputable section
namespace FH.R8
open FH.R5 (Tl Itm item3)
open FH.R6 (cnD CstB6)
open FH.HI FH.PA FHG

def cstVar (Cf : ℝ → ℝ) (D : Local) : CstF := fun F =>
  FH.CN.cstS Cf 256 F.X.P₀.K (max 0 (cnD D)) F

theorem cstJoint (T : Tl) (Cf : ℝ → ℝ) (D : Local) (t : Fix3 → Thr) :
    @CstB6 (item3 T) Cf D (cstVar Cf D) t ∧
    @FH.CN.CstLC (item3 T) D (cstVar Cf D) t := by
  refine ⟨⟨256, le_rfl, fun F hF _ => ⟨max (Cf 256) 1, le_max_left _ _, fun q hq =>
    ⟨⟨⟨?_, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩, le_max_right _ _⟩⟩⟩,
    fun _ _ _ _ _ => ⟨le_rfl, le_rfl, le_rfl⟩⟩
  have h : Itm T F := by unfold FHGR.U.Adm3 at hF; exact hF
  have hs := h.ok.s
  have h1 := h.rho
  have h2 := h.rhoK
  have r1 : 1 ≤ q.r₀ := (Real.one_le_exp (by positivity)).trans hq.r
  constructor <;> simp only [cq, cstVar, FH.CN.cstS]
  · norm_num
  · exact le_rfl
  · norm_num
  · exact_mod_cast ((by norm_num : (1 : ℕ) ≤ 256).trans h.ok.x.kk.2.1)
  · refine ⟨by linarith, h2, by linarith, ?_⟩
    have : (26800 : ℝ) ^ 3 ≤ F.rh ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
    refine le_trans ?_ this
    linarith
  · exact ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩
  · norm_num
  · norm_num
  · exact ⟨le_max_left _ _, le_rfl, r1, hq.e0.1, le_max_right _ _⟩

/-- One can impose an absolute lower bound in Test 7 before choosing C₀,
    without changing the dependencies allowed to any choice function. -/
def test7 (T : Tl) : Tl := { T with C0t := fun X => max 2 (T.C0t X) }

theorem test7_ok {T : Tl} (h : T.Ok) : (test7 T).Ok :=
  ⟨h.Cra, h.Cgen, h.cPm, h.hs, h.C4⟩

theorem test7_le {T : Tl} {F : Fix3} (h : Itm (test7 T) F) : Itm T F ∧ 2 ≤ F.X.P₀.C₀ :=
  ⟨⟨h.ok, h.h0le, h.hh, h.hB, h.cB, h.BcP, h.Bdy, (le_max_right _ _).trans h.C0,
     h.rho, h.rhoK, h.rhot, h.c4⟩, (le_max_left _ _).trans h.C0⟩

theorem joint_test7 {T : Tl} (h : T.Ok) (Cf : ℝ → ℝ) (D : Local) (t : Fix3 → Thr) :
    ∃ T' : Tl, T'.Ok ∧ (∀ F, Itm T' F → Itm T F ∧ 2 ≤ F.X.P₀.C₀) ∧
      @CstB6 (item3 T') Cf D (cstVar Cf D) t ∧ @FH.CN.CstLC (item3 T') D (cstVar Cf D) t :=
  ⟨test7 T, test7_ok h, fun _ hF => test7_le hF, cstJoint _ _ _ _⟩

/-- Select the D.14 working tolerance and raw-cell constant before h₀,
    the palette and K. Both choices preserve all previous item 3 tests. -/
def bounded (T : Tl) : Tl :=
  { T with Cra := max T.Cra (1024^7), hs := fun x => min (T.hs x) (1/1024) }

theorem bounded_ok {T : Tl} (h : T.Ok) : (bounded T).Ok :=
  ⟨h.Cra.trans (le_max_left _ _), h.Cgen, h.cPm, fun x => lt_min (h.hs x) (by norm_num), h.C4⟩

theorem bounded_raw (T : Tl) : 1024^7 ≤ (bounded T).Cra := le_max_right _ _

theorem bounded_hs (T : Tl) (x : FHG.Fixd) : (bounded T).hs x ≤ 1/1024 :=
  min_le_right _ _

theorem bounded_le {T : Tl} {F : Fix3} (h : Itm (bounded T) F) : Itm T F :=
  ⟨h.ok, h.h0le,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      h.ok.x.pos.1.le).trans (h.hh.trans (min_le_left _ _)),
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
      (by positivity)).trans (h.hB.trans (min_le_left _ _)),
    h.cB, h.BcP, h.Bdy, h.C0, h.rho, h.rhoK, h.rhot, h.c4⟩

#print axioms bounded_le
#print axioms bounded_ok
end FH.R8
#print axioms FH.R8.joint_test7
