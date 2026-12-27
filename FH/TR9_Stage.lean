/-
FH.TR9_Stage: the state `St` at every stage `k ≤ i + 1` of the actual prefix (`stK`). No axioms, no `sorry`.
-/
import FH.TR9_Torus
open MeasureTheory FH.C FH.PA  FH.HI
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.PF
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.TR9
open FH.PF.CN

set_option maxHeartbeats 3000000 in
/-- the state at the start of stage `k`, for the actual prefix; the setup is that of `FH.CY.GT.value_of` -/
theorem stK : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → ∀ Clow > 0, ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) →
    ∀ k ≤ i + 1, ∀ hor : Bool, St b q.ε (Pm' D F q μ m) d J hor g (cq cst F q) q.R₀ k (stB D b cst F q μ m d J hor g k).1 (stB D b cst F q μ m d J hor g k).2 := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.R6.CN.pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨fun Cv => max (Cf Cv) (69984 * Cv ^ 2), fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 Clow hCl => ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow + 1 }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ Cf Cv ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  let T : FH.C.Cst → ℝ := fun c => max (2 * c.C4) (max (2 * |c5|) (3 * (8 * |c5| * (Csh (lw c) + 1) + 16 * c.Cv)))
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ((t4 F).sup ⟨0, fun a b r e => max (R (cst F a b r e)) (T (cst F a b r e)), 1, one_pos⟩), fun F hF hτ q hq μ m S i g hS hi hs g0 g1 d J _ _ ed eJ hd hJ hl k hki hor => ?_⟩
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show Cf Cv ≤ c.C4; rw [c3]; exact (le_max_left _ _).trans h4'⟩
  have hRT : max (R c) (T c) ≤ q.R₀ := hq.right.right.R.2
  have hR : R c ≤ q.R₀ := (le_max_left _ _).trans hRT
  have hT := (le_max_right _ _).trans hRT
  have hR' : R c = (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have th : Th (lw c) c5 q.R₀ := ⟨R1, (le_max_left _ _).trans hT, (le_max_left _ _).trans ((le_max_right _ _).trans hT), (le_max_right _ _).trans ((le_max_right _ _).trans hT)⟩
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ
  have lcp := h4 Clow hCl F hF hτ q hq.right.left (hLC F hF hτ q hq.left.left) μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ hl
  have ne0 : ∀ a, ((famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g)).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC d J (Pm' D F q μ m) hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (d : ℝ) (J : ℝ)
    rw [eR]; exact le_min hd hJ
  have LL : ∀ k ≤ i, LCrS (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g))) g ((lw c).Rj q.R₀ k) (stage (lw c) q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g)) k).1 (lw c).r₀ (lw c).K (lw c).Ccl (lw c).ccl (lw c).Clow :=
    fun k hk => by rw [stage_low]; exact lcp k hk
  have pre := H q.R₀ hR (pmC d J (Pm' D F q μ m) hor) (mGB d J) KiB g agB (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g))) i (md.lw (Clow + 1)) (spn_ok _ ne0) (inp.lw (Clow + 1)) (fun a => FH.CN.spn_lokS _ (fun a => inp.flag a) a) per LL
  have pr : Pre5 (mGB d J) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g))) agB c q.R₀ k (stB D b cst F q μ m d J hor g k).1 (stB D b cst F q μ m d J hor g k).2 := by
    have := pre k hki; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have d4 : 4 ≤ d := by have : (4:ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have h69 : 69984 * (lw c).Cv ^ 2 ≤ (lw c).C4 := by show 69984 * c.Cv ^ 2 ≤ c.C4; rw [c2, c3]; exact (le_max_right _ _).trans h4'
  have hN : ∀ a, ((stB D b cst F q μ m d J hor g k).1.sup a).Nonempty := FH.PF.CN.stage_ne md c1 R1 _ k
  have m5 := md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) hor g0 g1 c1.s.2.2
  refine ⟨c1, R1, th.h2, md, spn_ok _ ne0, pr, hN, fun y hy => ?_⟩
  have e := FH.PF.CN.C_5_all (md.lw (Clow + 1)) hG.1 th (spn_ok _ ne0) h69 m5 (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ g)) i per LL (fun k hk => pre k (hk.trans (Nat.le_succ i))) k hki y hy
  rw [stage_low] at e; exact e
#print axioms stK
end FH.TR9
