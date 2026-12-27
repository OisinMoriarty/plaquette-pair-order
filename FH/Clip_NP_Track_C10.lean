/-
The original C10T for the actual prefix, using the current Clow
threshold and the simple-free-clock lower bridge.
-/
import FH.Clip_NP_Track_Sum
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB 
open FHG hiding Fld C17
open FH.R5 (c10T_of2 Mx)
open FH.R6.CN (LCrS LokS StartS)
open FHGR.U (Adm3 LC2 C10T2)
open FH.CN (CstLC ChT canB6_of)

set_option maxHeartbeats 4000000 in
theorem c10_B6S : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → CanB6 D b cst t3 → SimplePath.Paired D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (prefB D b cst)) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.R6.CN.pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 hLC h3 h4 => c10T_of2 ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  set C₄₀ := Cf Cv
  intro Clow hCl F hF hτ
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow + 1 }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  refine ⟨4 * 211 ^ 12 * F.rh ^ 12 * C4, fun a b' r e => if 0 < (cst F a b' r e).cs then (cst F a b' r e).cs else 1, fun a b r e => by dsimp only; split_ifs with h <;> [exact h; exact one_pos],
    (((t1 F).sup (t2 F)).sup ((t3 F).sup (t4 F))).sup ⟨0, fun a b r e => R (cst F a b r e), 1, one_pos⟩, fun q hq μ m S i g y hS hi hs g0 g1 hy hl => ?_⟩
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show C₄₀ ≤ c.C4; rw [c3]; exact h4'⟩
  have hR : R c ≤ q.R₀ := hq.right.R.2
  have hR' : R c = (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  -- the torus
  set n := sid (FHG.Rj F q (i + 1)) with hn
  obtain ⟨n1, n2⟩ := sid_ge (FHG.Rj F q (i + 1))
  have mo : ∀ k ≤ i + 1, 200 * FHG.Rj F q k ≤ n := fun k hk => by
    have := Rj_mono hF (by linarith : 0 < q.R₀) (i + 1) hk; linarith
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left.left hq.left.left.right μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega))
  have lcp := h4 Clow hCl F hF hτ q hq.left.right.right (hLC F hF hτ q hq.left.left.left) μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega)) hl
  have rep : ∀ k ≤ i + 1, ∀ y' : FHG.Fld, y'.hor = y.hor → ‖FH.W.cx y'‖ ≤ (cq cst F q).del q.R₀ k → ∀ X h mk, prefB D b cst F q μ m k y' g X h mk = prefTB D b cst F q μ m n n k y' g X h mk :=
    fun k hk y' hy' hn' X h mk => by rw [h3 F hF hτ q hq.left.right.left μ m k y' g g0 g1 hn' n n n2 n2 (mo k hk) (mo k hk)]
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have rh1 : 1 ≤ F.rh := by rw [← e1]; linarith [c1.r.1]
  have rs : FHG.Rj F q (i + 1) = F.rh * FHG.Rj F q i := by unfold FHG.Rj; rw [pow_succ]; ring
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC n n (Pm' D F q μ m) y.hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (n : ℝ) (n : ℝ)
    rw [eR, min_self]; refine le_trans ?_ n1; rw [rs]
    nlinarith
  let s : FH.R6.CN.Data := ⟨D,b,cst,F,q,μ,m,g,Clow,rk⟩
  have pr : Tower s n n y.hor i :=
    start c1 R1 (H q.R₀ hR) ⟨md,inp⟩ per lcp
  have hy' : ‖FH.W.cx y‖ ≤ c.del q.R₀ (i + 1) := by
    refine (FHGR.U.R3.cx_le y).trans (hy.trans (le_of_eq ?_))
    show (if 0 < c.cs then c.cs else 1) / _ = c.cs / _
    rw [if_pos c1.s.1, eR]
  have C41 : 1 ≤ c.C4 := c1.pos.2.2.2.2
  have K0 : 0 ≤ c.C4 * c.Rj q.R₀ i ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i)) := by rw [eR]; positivity
  refine ⟨fun X => if fits n n X then (budget s n n y.hor i (img n n X)).toReal else 0, fun X h mk => ?_, fun z T hT => ?_⟩
  · rw [FH.P.modelP_pref hs, FH.P.modelP_pref hs, rep (i + 1) le_rfl y rfl hy' X h mk, rep i (Nat.le_succ i) y rfl (hy'.trans (FH.BR.del_anti c1 R1 i)) X h mk]
    unfold prefTB
    by_cases h0 : g = 0 ∧ pinIn X h
    · rw [if_pos h0, if_pos h0, sub_self, abs_zero]; dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0, if_neg h0]
    by_cases hf : fits n n X
    · dsimp only; rw [if_pos hf, if_pos hf, if_pos hf]
      exact diff pr hy' hf _ (fun p => h0 ⟨p.1,General.pin_shift _ _ p.2⟩) _
    · dsimp only; rw [if_neg hf, if_neg hf, if_neg hf, sub_self, abs_zero]
  · refine (fibre (pr.pre (i+1) le_rfl) K0 (n := n) le_rfl le_rfl z T hT).trans ?_
    -- arithmetic
    set r := FHG.Rj F q i
    have r0 : 0 < r := by linarith
    have nb : 1 + (n:ℝ) ≤ 211 * F.rh * r := by
      have c0 : ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) < 100 * FHG.Rj F q (i + 1) + 1 := Nat.ceil_lt_add_one (by rw [rs]; positivity)
      have e : (n:ℝ) = 2 * ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) + 8 := by rw [hn]; unfold sid; push_cast; ring
      have : 1 ≤ F.rh * r := one_le_mul_of_one_le_of_one_le rh1 ri
      rw [e]; rw [rs] at c0 ⊢; linarith
    have ex : Real.exp (-(c.lam q.R₀ i * 2 ^ i)) ≤ Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹ := by
      have l := lam_two c1 R1 i
      rw [eR, e2] at l
      have lg : 6 * Real.log r ≤ 200 * Real.log (2 * r) := by
        have h1 := Real.log_nonneg ri
        have h2 : Real.log r ≤ Real.log (2 * r) := Real.log_le_log r0 (by linarith)
        linarith
      have : (r ^ 6)⁻¹ = Real.exp (-(6 * Real.log r)) := by rw [Real.exp_neg, show (6:ℝ) * Real.log r = ((6:ℕ):ℝ) * Real.log r by norm_num, Real.exp_nat_mul, Real.exp_log r0]
      rw [this, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have e15 : r ^ (15 : ℝ) = r ^ 15 := by exact_mod_cast Real.rpow_natCast r 15
    change 4 * (1 + (n:ℝ)) ^ 12 * xj c q.R₀ i ≤ _
    rw [xj, eR, e15, c3]
    have C40 : 0 ≤ C4 := by rw [← c3]; linarith
    calc 4 * (1 + (n:ℝ)) ^ 12 * (C4 * r ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i))) ≤ 4 * (211 * F.rh * r) ^ 12 * (C4 * r ^ 9 * (Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹)) := by gcongr
      _ = _ := by field_simp


theorem c10_CN : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → ChT D b cst t3 → SimplePath.Paired D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (FH.R6.prefB D b cst)) := by
  obtain ⟨Cf, h⟩ := Track.c10_B6S
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 h2 h3 h4 => ?_⟩
  obtain ⟨t, hc⟩ := canB6_of hD h1 h3
  exact h hD h1 h2 hc h4


end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.c10_CN
