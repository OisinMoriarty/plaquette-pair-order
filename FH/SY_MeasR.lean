/-
FH.SY_MeasR: **the field `msy` (`MsyB`) of the list is a THEOREM**, and the field `sym` (`SymT`) is reduced to its two symmetry clauses (`rev`, `refl`): the clauses `meas` and `conn` are proved. The only premise is `CstB6` (constants of C.4; exists by `cstB6_ex`); no (LC_k).
No axioms, no `sorry`.
-/
import FH.SY_Meas
import FH.SY_B6
import FH.SY_Conn
import FH.HX_TZP
import FH.P_Tie
import FH.HX_SF
import FH.R6_All
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.SY
open FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB valB mrX mkS SymT
open FHG hiding Fld C17
open FHGR.U (Adm3)
open FH (Unit1 Timed cellTime History)
section
variable [FHGR.U.Item3]
/-- the fixed subgradient exists for small `ε` -/
theorem subP {D : Local} (hD : D.Good) : ∃ e > 0, ∀ ε μ, 0 < ε → ε ≤ e → |μ| < 1 → FHG.Sub (FH.P.modelP0 D) ε μ (FH.P.mP D ε μ) := by
  obtain ⟨e, he, h⟩ := FH.HX.SubE_of_G1 (FH.P.modelP_TieS D fun _ _ _ _ _ _ => fun _ _ _ => 0) (FH.HX.Pm.G_1_modelP hD fun _ _ _ _ _ _ => fun _ _ _ => 0)
  refine ⟨e, he, fun ε μ h0 h1 h2 => ?_⟩
  obtain ⟨m, hm⟩ := h ε μ h0 h1 h2
  exact FHG.Sub.of _ ⟨m, hm.1⟩
lemma muLt {D : Local} {F : Fix3} (hF : Adm3 F) {q : Par} {t : Thr} (hq : q.Ok F t) {S μ : ℝ} (hS : 1 ≤ S) (hi : InI (FH.P.modelP0 D) F q S μ) : |μ| < 1 := by
  have gp := (Adm3.ok hF).gpos
  have Λ1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine hq.e0.2.1.trans ?_
    have a : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-(3:ℝ)) := Real.exp_le_exp.2 (by nlinarith)
    have b := Real.add_one_le_exp (3:ℝ)
    have e : Real.exp (-(3:ℝ)) ≤ 1 / 4 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact a.trans e
  have a : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * S ^ (-F.δμ) := hi
  have b : S ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by unfold Fix3.δμ; linarith)
  nlinarith [hq.e0.1]
/-- **measurable in the times**, every stage, every field, `0 ≤ g ≤ 1` -/
theorem prefB_meas {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 →
      ∀ (k : ℕ) (y : FHG.Fld) (X : Finset Cell) (w : Word) (mk : FHG.Marks) (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => FH.R6.prefB D b cst F q μ m k y g X (hs w us ts) mk := by
  classical
  obtain ⟨t2, h2⟩ := inpC_SY hD (b := b) h1
  obtain ⟨Cv, hv8, h1⟩ := h1
  let R : FH.C.Cst → ℝ := fun c => if h : c.Ok then (Ms.preM c c5 14 h).choose else 0
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ⟨0, fun a b r e => max 1 (R (cst F a b r e)), 1, one_pos⟩, fun F hF hτ q hq μ m S g hS hi hs' g0 g1 k y X w mk n us => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hR1 : (1:ℝ) ≤ q.R₀ := (le_max_left _ _).trans hq.right.R.2
  have hR : R c ≤ q.R₀ := (le_max_right _ _).trans hq.right.R.2
  have hR' : R c = (Ms.preM c c5 14 c1).choose := dif_pos c1
  obtain ⟨-, H⟩ := (Ms.preM c c5 14 c1).choose_spec
  rw [hR'] at hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  set N := sid (FHG.Rj F q k) with hN
  obtain ⟨n1, n2⟩ := sid_ge (FHG.Rj F q k)
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S k g hS hi hs' g0 g1 N N y.hor n2 n2 n1 n1
  have per : 200 * c.Rj q.R₀ k ≤ (pmC N N (Pm' D F q μ m) y.hor).per := by
    show 200 * c.Rj q.R₀ k ≤ min (N : ℝ) (N : ℝ)
    rw [eR, min_self]; exact n1
  have p := H q.R₀ hR (pmC N N (Pm' D F q μ m) y.hor) (mGB N N) KiB g agB (famC (F0B b q.ε (Pm' D F q μ m) y.hor N N c.κ g)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor N N c.κ g))) k md inp per k (Nat.le_succ k)
  exact prefTB_meas p.2 X w mk n us
/-- **the field `msy`** -/
theorem msyB {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : MsyB D b cst := by
  obtain ⟨t, h⟩ := prefB_meas hD (b := b) h1
  obtain ⟨e, he, hs'⟩ := subP hD
  intro F hF hτ
  refine ⟨(t F).sup ⟨0, fun _ _ _ _ => 0, e, he⟩, fun Cy hC => ?_⟩
  have gp := (Adm3.ok hF).gpos
  obtain ⟨d0, h0⟩ : ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → 1 ≤ (d:ℝ) ∧ 2 * (d:ℝ) ^ (-F.γ) ≤ 1 := by
    have l := (tendsto_rpow_neg_atTop gp).comp tendsto_natCast_atTop_atTop
    have := (l.eventually (ge_mem_nhds (show (0:ℝ) < 1 / 2 by norm_num))).and (Filter.eventually_ge_atTop 1)
    obtain ⟨d0, h⟩ := Filter.eventually_atTop.1 this
    exact ⟨d0, fun d hd => ⟨by exact_mod_cast (h d hd).2, by have := (h d hd).1; simp only [Function.comp] at this; linarith⟩⟩
  refine ⟨d0, fun q hq μ d hd hi g y hg hy X w mk n us => ?_⟩
  obtain ⟨d1, d2⟩ := h0 d hd
  have mu := muLt hF hq.left d1 hi
  exact h F hF hτ q hq.left μ _ d g d1 hi (hs' q.ε μ hq.e.1 hq.right.e.2.2.2 mu) ((Real.exp_pos _).le.trans hg.1) (hg.2.trans d2) _ y X w mk n us
/-- what is left of the field `sym`: reversal for `RevSafe` histories and reflections, at zero field and rate -/
def SymR (D : Local) (b : SBas D) (cst : CstF) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ (S : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ →
  ∀ J ≤ Jd F q S, let Φ := FH.R6.prefB D b cst F q μ (FH.P.mP D q.ε μ) J FHG.Fld.zero 0
    (∀ X h m, FH.RevSafe h → Φ (X.image fun z => (z.1, -z.2 - 1)) h.grev (m.map fun p => (p.1, -p.2)) = Φ X h m) ∧
    ∀ ax X h m, Φ (X.image fun z => (FHG.reflSite ax z.1, z.2)) (h.grefl ax) (m.map fun p => (FHG.reflSite ax p.1, p.2)) = Φ X h m
/-- **the field `sym` from its two symmetry clauses** -/
theorem symT_of {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h : SymR D b cst) : FH.R6.SymT D b cst := by
  obtain ⟨t, hm⟩ := prefB_meas hD (b := b) h1
  obtain ⟨t', hc⟩ := supp_range h1 b
  obtain ⟨e, he, hs'⟩ := subP hD
  intro F hF hτ
  obtain ⟨t3, h⟩ := h F hF hτ
  refine ⟨((t F).sup (t' F)).sup (t3.sup ⟨0, fun _ _ _ _ => 0, e, he⟩), fun q hq μ S hS hi J hJ => ?_⟩
  obtain ⟨a, r⟩ := h q hq.right.left μ S hS hi J hJ
  have mu := muLt hF hq.left hS hi
  exact { rev := a, refl := r,
          meas := fun X w mk n us => hm F hF hτ q hq.left.left μ _ S 0 hS hi (hs' q.ε μ hq.e.1 hq.right.right.e.2.2.2 mu) le_rfl zero_le_one J _ X w mk n us
          conn := fun X hX w mk => (hc F hF hτ q hq.left.right μ _ J _ 0 mk).2 X hX w }
end
end FH.SY
#print axioms FH.SY.prefB_meas
#print axioms FH.SY.msyB
#print axioms FH.SY.symT_of
