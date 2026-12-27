/-
TT: the field `shift` of the top theorem, in its exact form: FH.CY.GT.NeedShift for the actual stages,
prefix and constants. Threshold and large supports as in FH/CY_HTurn (energy_at); the chart hypothesis
Turn is not used.
-/
import FH.TT_Stage
import FH.CY_NeedShift
import FH.CT_Chart
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.TT
open FH.CY.GT
open FH.R6 FH.C FH.HI FH.PA
open FH.R6.CN
open FH.CN (CstLC ChT Sc fits_small canB6_of crd cdf_small LocI FR fam0)
open FH.PB (Spn F0B Shw MkB HB Can unB dP_tri dP_symm)
open FH.RiskH.Prim (hit)
open FHG (Fix3 Par Thr tcells)
open FHGR.U (Adm3)
variable [FHGR.U.Item3]

theorem need_shift_of {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF}
    {t1 t3 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h3 : ChT D b cst t3) :
    ∃ t, NeedShift D b cst t := by
  classical
  obtain ⟨tc,hc⟩ := canB6_of hD h1 h3
  obtain ⟨Cv,hv,h1⟩ := h1
  let R : Cst → ℝ := fun c =>
    if h : c.Ok ∧ 256 ≤ c.Cv then (FH.CN.sinvC c h.1 h.2).choose else 0
  refine ⟨fun F => ((t1 F).sup (tc F)).sup
    ⟨0,fun a b' r e => max 3000 (R (cst F a b' r e)),1,one_pos⟩,?_⟩
  intro F hF hτ q hq μ m k y g g0 g1 hy d J _ _ ed eJ hd hJ G Γ hΓ hG w n ev ts hr kc hcl X hX hdis
  rw [← hc F hF hτ q hq.left.right μ m k y g g0 g1 hy d J ed eJ hd hJ]
  obtain ⟨C4,-,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok,cv,-⟩,e1,-⟩,-⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hbig : max 3000 (R c) ≤ q.R₀ := hq.right.R.2
  have R30 : 3000 ≤ q.R₀ := (le_max_left _ _).trans hbig
  have R28 : 2800 ≤ q.R₀ := by linarith
  have hR : R c ≤ q.R₀ := (le_max_right _ _).trans hbig
  have hgood : c.Ok ∧ 256 ≤ c.Cv := ⟨ok,by rw [cv]; exact hv⟩
  have hR' : R c = (FH.CN.sinvC c hgood.1 hgood.2).choose := dif_pos hgood
  obtain ⟨-,sv⟩ := (FH.CN.sinvC c hgood.1 hgood.2).choose_spec
  rw [hR'] at hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by
    unfold FH.C.Cst.Rj FHG.Rj
    rw [e1]
  have mo : ∀ i j, i ≤ j → FHG.Rj F q i ≤ FHG.Rj F q j := fun i j h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF.ok.s.2.1.le h) (by linarith)
  have R0' : FHG.Rj F q 0 = q.R₀ := by unfold FHG.Rj; rw [pow_zero,mul_one]
  have R2 : ∀ i, 2800 ≤ FHG.Rj F q i := fun i => R28.trans (R0' ▸ mo 0 i (Nat.zero_le _))
  have κ0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  have np : ¬ (g = 0 ∧ pinIn X (trial d J w Γ ts ev).lift) := fun h =>
    free_support hΓ (hr.pins h.1) w ts hdis h.2
  have mark := marks_empty (d:=d) (J:=J) hdis
  rcases k with _ | k
  · have z : classValue (stB D b cst F q μ m d J y.hor g 0).1 ⟨_,kc⟩ ∅ (FH.W.cx y)
        (projection d J X) = 0 := by
      haveI : IsEmpty (stB D b cst F q μ m d J y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
      exact tsum_empty
    rw [z]
    unfold prefTB valB
    split_ifs
    · haveI : IsEmpty (stB D b cst F q μ m d J y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
      exact tsum_empty.symm
    · rfl
    · rfl
  have big : ∀ u, (∃ i, i < k+1 ∧ ∃ b', (stB D b cst F q μ m d J y.hor g (k+1)).1.sup u =
      Bl b' (4*FHG.Rj F q i)) := by
    intro u
    obtain ⟨i,hi,b',e⟩ := FH.CN.sup_ball c q.R₀
      (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)) (k+1) u
    exact ⟨i,hi,b',by rw [← eR]; exact e⟩
  by_cases hsmall : (cdiam X:ℝ) ≤ 9*FHG.Rj F q k
  swap
  · have z : classValue (stB D b cst F q μ m d J y.hor g (k+1)).1 ⟨_,kc⟩ ∅ (FH.W.cx y)
        (projection d J X) = 0 := by
      refine (tsum_congr fun u => if_neg fun hu => hsmall ?_).trans tsum_zero
      obtain ⟨i,hi,b',e⟩ := big u
      rw [e] at hu
      have a1 := R2 i
      have a2 := mo i (k+1) hi.le
      exact (flat hX.tiny hu (by linarith) (by linarith)).trans
        (by linarith [mo i k (by omega)])
    rw [z]
    unfold prefTB
    rw [if_neg np]
    split_ifs with hf
    · unfold valB
      split_ifs with hw
      · refine ((tsum_congr fun u => if_neg fun hu => hsmall ?_).trans tsum_zero).symm
        obtain ⟨i,hi,b',e⟩ := big u
        rw [e] at hu
        have a1 := R2 i
        have a2 := mo i (k+1) hi.le
        exact (FH.CN.wid hf hu (by linarith) (by linarith) (by linarith)).trans
          (by linarith [mo i k (by omega)])
      · rfl
    · rfl
  have r3 := R2 k
  have r4 := mo k (k+1) (Nat.le_succ k)
  have hf : fits d J X := fits_small hX.tiny.1
    (by have : (4*cdiam X+16:ℝ) ≤ d := by linarith
        exact_mod_cast this)
    (by have : (4*cdiam X+16:ℝ) ≤ J := by linarith
        exact_mod_cast this)
  have n4 : 4 ≤ d := by exact_mod_cast (show (4:ℝ) ≤ d by linarith)
  have m4 : 4 ≤ J := by exact_mod_cast (show (4:ℝ) ≤ J by linarith)
  have F1 := fun a => fam0 (J:=J) hD b hq.left.left.e.1 (Pm' D F q μ m) y.hor ed n4 c κ0 g R28 a
  have v1 := sv q.R₀ hR d J (Pm' D F q μ m) y.hor g _ (fun a => (F1 a).1) (fun a => (F1 a).2)
  -- the view of the actual history, and a history that shows its translate
  have V := trial_view hΓ hG (by omega) hr.simp kc hcl (open_in hX) hdis
  have L := V.look (by omega : 3 ≤ d)
  obtain ⟨ω₁,ω',-,Q,-⟩ := move (inside m4 hf) (⟨_,kc⟩ : HB d J) hcl (sA d X)
  have w4 : ∃ ω : HB d J, Shw (FH.shiftCells (sA d X) (sT J X) X)
      ((trial d J w Γ ts ev).lift.shift (sA d X) (sT J X)) ω :=
    (Q.view V).witness (by omega) (FH.P84S.indoor m4 hf)
  unfold prefTB
  rw [if_neg np,if_pos hf]
  erw [mark]
  unfold valB
  rw [dif_pos w4]
  refine core (b:=b) (ε:=q.ε) (P:=Pm' D F q μ m) (hor:=y.hor) (κ:=c.κ) (g:=g) (R₁:=3000) (R₂:=FHG.Rj F q k)
    (R₀:=q.R₀) (C:=c) (k:=k+1) hD le_rfl (le_min (by linarith) (by linarith))
    (fun i hi => ?_) (fun i _ => v1 i) (FH.W.cx y) m4 hf (by linarith) (by linarith) hcl L w4.choose_spec
  rw [eR]
  have a1 := mo 0 i (Nat.zero_le _)
  rw [R0'] at a1
  exact ⟨R30.trans a1,mo i k (by omega),by linarith⟩

/-- **the field `shift`** (its hypotheses are those that stand next to the field) -/
theorem need_shift {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) (b : SBas D) {cst : CstF}
    {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : ∃ t, FH.CY.GT.NeedShift D b cst t := by
  obtain ⟨t3,h3⟩ := FH.CT.cht hD b cst
  exact need_shift_of hD h1 h3
end FH.TT
#print axioms FH.TT.need_shift
