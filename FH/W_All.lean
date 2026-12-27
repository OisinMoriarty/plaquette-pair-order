/-
FH.W_All: the interface of Parts B and C to Parts F and G. `PartBC` lists what is assumed (5 fields); each theorem `field_*` proves one former field of `OnD`, `CoreU`.
`Assumed`, `OnD`, `DIn`, `Asm14R` are neither used nor imported. `G_9_of` shows that the new forms (with `m ∈ ∂p_∞(μ)`) suffice for Theorems G.8 and G.9.
Text: the working text.md. NOT JOINED: `b12`, `scr7`, `clear`, `trace`, `pin`, `cmp`, and `b13` only to the pointwise Theorem B.13 (`FH.U.W.B13F`). NOT SHOWN: that the prefix of the matrix
model satisfies `FH.W.OutC` (FH.W_C17). No axioms, no `sorry`.
-/
import FH.W_WF
import FH.W_Rank
import FH.W_B13
import FH.W_LC
import FH.W_Pre
import FH.W_G9
import FH.U_G7
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHGR.U.W
open FHG
set_option linter.unusedSectionVars false
variable [Item3]

/-- what is assumed of Parts B and C; `rk₀` is a rank rule on the graphs of Part B -/
structure PartBC (rk₀ : FH.B.RankRule) (M : Model) : Prop where
  /-- GLUE (definition): `rk₀` is the rank rule of B.D3, for the grain `b₀` (every grain `𝖡` is a multiple). Exists: `FH.BR.rank_exists_loc` -/
  rkB : FH.B.RankOk FH.b₀ rk₀
  /-- GLUE (definition): it reads the crossing edges of the cube only (B.D3: "and only these") -/
  rkL : FH.BR.RankLoc rk₀
  /-- RESULT: Proposition C.10 (with Lemma C.8 at real fields in the disc `δ_i`), for `M.pref` -/
  c10 : C10T (FH.T.pull (FH.W.rkF rk₀)) M
  /-- GLUE and RESULT C.11(c): the prefix is empty at stage 0; locality, periods, symmetries, no pins, measurability -/
  pfx : PrefS M
  /-- RESULT: Theorem B.10(2) at rate 0 -/
  b10 : B10T (FH.T.pull (FH.W.rkF rk₀)) M

variable {rk₀ : FH.B.RankRule} {M : Model}
local notation "rkG" => FH.T.pull (FH.W.rkF rk₀)

theorem field_rkok (h : PartBC rk₀ M) : FH.RankOk (FH.W.rkF rk₀) := FH.W.rankOk_of h.rkB
theorem field_rkc (h : PartBC rk₀ M) : FHGR.RkCh rkG := FH.W.rkCh_of h.rkL
theorem field_wf (h : PartBC rk₀ M) : FH.U.Need_WF (FH.W.rkF rk₀) := FH.W.need_WF (field_rkok h)
theorem field_caps (h : PartBC rk₀ M) (X : FH.Fixd) : FH.U.Need_CapsNear (FH.W.rkF rk₀) X := FH.W.need_CapsNear (field_rkok h) X
theorem field_b13 {rk : FH.RankRule} {X : FH.Fixd} (hX : FH.FixOk X) (h : FH.U.W.B13F rk X) : FH.U.Need_B_13 rk X := FH.U.W.need_B13 hX h
theorem field_c10z (h : PartBC rk₀ M) : C10zS rkG M := c10z_of h.c10
theorem field_c10y (h : PartBC rk₀ M) : C10yS rkG M := c10y_of h.c10
theorem field_c11 (h : PartBC rk₀ M) : C11preS rkG M := c11_of (field_c10z h) h.pfx
theorem field_lc0 (h : PartBC rk₀ M) (pb : Pbd M) : LC0S rkG M := lc0_of h.b10 pb (field_c10z h) (field_c11 h)
theorem field_preCh (h : PartBC rk₀ M) (hM : M.Ok) (pb : Pbd M) : PreCh rkG M := preCh_of hM (field_lc0 h pb) (field_c10z h) (field_c11 h)
/-- the forms of Theorem C.11 used in Parts F, G, J -/
theorem c11_forms (h : PartBC rk₀ M) (hM : M.Ok) (pb : Pbd M) : C11at rkG M ∧ C11D rkG M ∧ A1at rkG M ∧ C11tl rkG M :=
  ⟨c11at_of (field_lc0 h pb) (field_c11 h), c11D_of hM (field_lc0 h pb) (field_c11 h), a1at_of (field_lc0 h pb) (field_c11 h), c11tl_of (field_lc0 h pb) (field_c10z h) (field_c11 h)⟩

/-- the other inputs of Theorems G.8, G.9 (not derived) -/
structure RestG9 (rk : RankRule) (M : Model) : Prop where
  /-- GLUE -/
  ok : M.Ok
  /-- STANDARD -/
  pbd : Pbd M
  /-- RESULT: Theorem B.13, Lemma B.12 for the actual kernels (Lemma G.7, range 1). NOT joined to `B_12R`, `B_13R`: skew factor, field `y`, prefix at `(y,g)` -/
  scr7 : Scr7 rk M
  /-- RESULT: Lemma G.7, range 2 -/
  cmp7 : Cmp7 rk M
  /-- RESULT: Lemma G.7, terminal sides -/
  term7 : Term7 rk M
  /-- RESULT: the clearing of Theorem B.10 at rate `g` -/
  clear : ClearS rk M
  /-- RESULT: flag and edge step of G.9(a) -/
  top : TopStepS rk M
  /-- RESULT: C.11(e), C.12(d) -/
  trace : TraceB rk M
  /-- RESULT: (G19) -/
  id19 : Id19 M
  /-- RESULT: C.13, C.12(b) -/
  pin : PinOffS rk M
  /-- RESULT: Lemma G.1 for the doubled trace -/
  g1 : G1per M
theorem G_9_of (h : PartBC rk₀ M) (r : RestG9 rkG M) : G_8S rkG M ∧ G_9 rkG M := by
  have g7 := G7v_of (field_rkc h) r.pbd r.scr7 r.cmp7 r.term7
  have g8 := G8_of g7 (field_c10z h) (field_lc0 h r.pbd) r.clear
  exact ⟨g8, G9_of r.ok.pos.1 g7 g8 (field_c10y h) r.top r.trace r.id19 r.pin r.g1⟩

/-! ## sanity: the assumptions on the prefix and on the rank rule are consistent -/
theorem rank_sat : ∃ rk₀, FH.B.RankOk FH.b₀ rk₀ ∧ FH.BR.RankLoc rk₀ := FH.BR.rank_exists_loc FH.b₀
theorem pref_sat (rk : RankRule) (h0 : M.pref = fun _ _ _ _ _ _ _ _ _ => 0) : C10T rk M ∧ PrefS M := by
  have R0 : ∀ {F : Fix3} {q : Par} {t : Thr}, q.Ok F t → 0 < q.R₀ := fun hq => R0_pos hq
  let t : Thr := ⟨0, fun _ _ _ _ => 0, 1, one_pos⟩
  constructor
  · intro Cl _ F hF _
    refine ⟨0, fun _ _ _ _ => 1, fun _ _ _ _ => one_pos, t, fun q hq μ m D i g y _ _ _ _ _ _ _ => ⟨fun _ => 0, fun X h mk => by simp [h0], fun z S _ => by simp⟩⟩
  · intro F hF _
    refine ⟨t, fun q hq μ D _ _ => ⟨fun X h mk => by simp [h0], fun J _ => ?_⟩⟩
    constructor <;> intros <;> simp only [h0]
    exact measurable_const

/-- the restated fields are the old ones restricted to `m ∈ ∂p_∞(μ)` and `d ≥ 1`; same `LC`, `C17`, `PotOkM` -/
theorem old_forms {rk : RankRule} : (FHGR.U.C10z rk M → C10zS rk M) ∧ (FHGR.U.C10y rk M → C10yS rk M) ∧ (FHGR.U.C11pre rk M → C11preS rk M) ∧ (FHGR.U.LC0 rk M → LC0S rk M) ∧
    (FHGR.U.Clear rk M → ClearS rk M) ∧ (FHGR.U.PinOff rk M → PinOffS rk M) ∧ (FHGR.U.TopStep rk M → TopStepS rk M) := by
  refine ⟨fun h C hC F hF hτ => ?_, fun h C hC F hF hτ => ?_, fun h C hC F hF hτ => ?_, LC0.S, fun h F hF hτ s C C' => ?_, fun h F hF hτ C hC => ?_, fun h F hF hτ s C C' => ?_⟩
  · obtain ⟨c, t, h⟩ := h C hC F hF hτ; exact ⟨c, t, fun q hq μ m d i g _ a _ => h q hq μ m d i g a⟩
  · obtain ⟨c, t, h⟩ := h C hC F hF hτ
    refine ⟨c, t, fun Cy hy => ?_⟩
    obtain ⟨d0, h⟩ := h Cy hy; exact ⟨d0, fun q hq μ m d i g y a b _ => h q hq μ m d i g y a b⟩
  · obtain ⟨t, h⟩ := h C hC F hF hτ; exact ⟨t, fun q hq μ m D J a b _ => h q hq μ m D J a b⟩
  · obtain ⟨t, h⟩ := h F hF hτ s C C'; exact ⟨t, fun q hq μ m d j g a _ => h q hq μ m d j g a⟩
  · obtain ⟨t, h⟩ := h F hF hτ C hC
    refine ⟨t, fun Cy hy n => ?_⟩
    obtain ⟨n', d0, h⟩ := h Cy hy n; exact ⟨n', d0, fun q hq μ m d J z a b c _ => h q hq μ m d J z a b c⟩
  · obtain ⟨t, h⟩ := h F hF hτ s C C'
    refine ⟨t, fun Cy hy => ?_⟩
    obtain ⟨d0, h⟩ := h Cy hy; exact ⟨d0, fun q hq μ m d J g y a b c _ => h q hq μ m d J g y a b c⟩
example (h : PartBC rk₀ M) (r : RestG9 rkG M) : FHGR.U.G_9 rkG M := (G_9_of h r).2

end FHGR.U.W
#print axioms FHGR.U.W.old_forms
#print axioms FHGR.U.W.field_wf
#print axioms FHGR.U.W.field_caps
#print axioms FHGR.U.W.field_b13
#print axioms FHGR.U.W.field_preCh
#print axioms FHGR.U.W.c11_forms
#print axioms FHGR.U.W.G_9_of
#print axioms FHGR.U.W.pref_sat
