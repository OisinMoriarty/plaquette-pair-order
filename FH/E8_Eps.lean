/-
C.12(a), second differences of the torus potential of the actual prefix.
The scale is chosen before the candidate parameters. All three
evaluations use the same history, also for nonempty marker lists.
-/
import FH.E8_Inc
import FH.U_T2
import FH.W_G8
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E8
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17
open FHGR.U (Adm3 Inp SPrAll)
open FHGR.U.W (G_8S)
open FH.T.U (Eps2N)
open FH.P (modelP)
open FH.CN (ChT CstLC LCbrS)

theorem eps_of [FHGR.U.Item3] {rk : FHG.RankRule} {M : Model}
    (hM : M.Ok) (h0 : ∀ F q μ Y g X w m, M.pref F q μ 0 Y g X w m = 0)
    (inc : Increment rk M) (g8 : G_8S rk M) : Eps2N rk M := by
  obtain ⟨Clow,hCl,lc⟩ := g8
  intro ε hε F hF hτ s₀
  obtain ⟨t1,H⟩ := inc ε Clow hε hCl F hF hτ
  obtain ⟨t2,L⟩ := lc F hF hτ s₀
  obtain ⟨d1,hd⟩ := FHGR.log_small F.M
  refine ⟨t1.sup t2, max (max d1 1) (2 ^ (1 / F.γ)), ?_⟩
  intro q D hp d J hdl hdD _ μ m hμ hs
  simp only [max_le_iff] at hdl
  obtain ⟨⟨l1,d0⟩,B4⟩ := hdl
  have I : FHGR.U.Inp rk M F q s₀ μ m (2 * Real.log (2+d)^F.M) := by
    refine ⟨fun s s1 s2 => ?_,hp.2.2 d μ m d0 hμ hs⟩
    have a := hd d l1
    have gap := hF.x.gap.2.trans (min_le_right _ _)
    have s0 : 0 < s := by have := hp.1.Df.2; linarith
    exact hp.2.1 s μ m s1 (by nlinarith) (InI.mono hF hM hp.1.e0.1 s0 (by linarith) hμ) hs
  refine ⟨ε,le_rfl,?_⟩
  intro g y h hg _ hy hh w base mk
  have g0 : 0 < g := lt_of_lt_of_le (Real.exp_pos _) hg.1
  have g1 : g ≤ 1 := by
    have γ0 := hF.gpos
    have a : (2:ℝ) ≤ (d:ℝ) ^ F.γ := by
      have := Real.rpow_le_rpow (by positivity) B4 γ0.le
      rwa [← Real.rpow_mul zero_le_two, one_div, inv_mul_cancel₀ γ0.ne', Real.rpow_one] at this
    have b : (d:ℝ) ^ (-F.γ) ≤ 2⁻¹ := by rw [Real.rpow_neg (Nat.cast_nonneg _)]; exact inv_anti₀ two_pos a
    linarith [hg.2]
  have l := L q hp.1.right μ m d g hμ hs (Or.inl hg) I
  let P := fun k Y => M.pref F q μ k Y g
  refine lift_sec (P:=P (Jd F q d)) (y:=y) (h:=h) ?_ w base mk
  intro ω mk' z T hT
  refine accum (N:=Jd F q d) (B:=h.nm) hε (fun k X => sec (P k) y h X ω mk') T ?_ ?_
  · intro X; simp [P,sec,h0]
  · intro i hi
    exact H q hp.1.left μ m d i g y h d0 hμ hs g0.le g1 hi hy hh
      (fun k hk => l k (hk.trans_lt hi)) ω mk' z T hT

theorem eps2 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local}, D.Good →
    ∀ {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → ChT D b cst t3 → LCbrS D b cst rk t4 →
    (modelP D (prefB D b cst)).Ok → G_8S rk (modelP D (prefB D b cst)) →
    Eps2N rk (modelP D (prefB D b cst)) := by
  obtain ⟨Cf,H⟩ := increments
  refine ⟨Cf,fun {_ D} hD {b cst rk t1 t3 t4} h1 h2 h3 h4 hM g8 => ?_⟩
  obtain ⟨t,hc⟩ := FH.CN.canB6_of hD h1 h3
  exact eps_of hM (fun F q μ Y g X w m => prefB_zero (D:=D) (b:=b) (cst:=cst) (F:=F) (q:=q)
    (μ:=μ) (m:=FH.P.mP D q.ε μ) Y g X w m) (H hD h1 h2 hc h4) g8

end FH.E8
#print axioms FH.E8.eps_of
#print axioms FH.E8.eps2
