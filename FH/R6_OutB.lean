/-
FH.R6_OutB: **Proposition C.10 for the definite prefix on `pmC`** (`c10_B6`), and the class of the path model: `inpC` replaces the NAMED `inpB` of the fifth repair. Of `inpB` remain NAMED two clauses, both measurability: `KerJ` (the kernels are measurable in cube, marks and record together), `AdmJ` (so is admission). All other clauses of `Mod2`, `RestB`, `In5` are proved. The constants of C.4: `CstB6`, exist by `cstB6_ex`. No axioms, no `sorry`.
-/
import FH.R6_Pref
import FH.R6_Geo
import FH.R6_Bc
import FH.R6_LocR
import FH.R6_Bal
import FH.R6_C2
import FH.R6_Kq
import FH.R6_In5
import FH.HX_WR
import FH.PC_Cst
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.C FH.HI FH.PA FH.PB
open FHG hiding Fld C17
open FH.R5 (c10T_of2 Mx)
section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2 C10T2)
def KerM (M : PM) (mG : MeasurableSpace (ML M)) (g : ℝ) : Prop := Measurable fun p : M.Cb × ML M × M.Ext => M.ker g p.1 p.2.1 p.2.2
def AdmM (M : PM) (mG : MeasurableSpace (ML M)) (g : ℝ) : Prop := MeasurableSet {p : M.Cb × M.Hist × ML M | M.adm g p.1 (M.ext p.1 p.2.1 p.2.2)}
/-- NAMED (measurability; for a fixed cube and fixed marks PROVED: `kerC_meas`): `(Q,G,e) ↦ μ^Q_G(·|e)` is measurable -/
def KerJ : Prop := ∀ (P : Params) (hor : Bool) (g : ℝ), 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], KerM (pmC d J P hor) (mGB d J) g
/-- NAMED (measurability): admission is measurable in cube, history and marks -/
def AdmJ : Prop := ∀ (P : Params) (hor : Bool) (g : ℝ), 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], AdmM (pmC d J P hor) (mGB d J) g
/-- lower bound for `C_n` of C.4 (constant of (C2)) -/
def cnD (D : Local) : ℝ := 16641 * (9 + 5281 * D.τ)
/-- the constants of C.4: `C_v ≥ 256`, `C_n ≥ cnD D`. Exist: `cstB6_ex` -/
def CstB6 (Cf : ℝ → ℝ) (D : Local) (cst : CstF) (t : Fix3 → Thr) : Prop := ∃ Cv : ℝ, 256 ≤ Cv ∧ ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ C4, Cf Cv ≤ C4 ∧ ∀ q : Par, q.Ok F (t F) → CsOk (cq cst F q) Cv C4 F q ∧ cnD D ≤ (cq cst F q).Cn
theorem cstB6_ex (Cf : ℝ → ℝ) (D : Local) {K Cn : ℝ} (k1 : 1 ≤ K) (n0 : 0 ≤ Cn) (hn : cnD D ≤ Cn) (hr : ∀ F : Fix3, Adm3 F → 26800 ≤ F.rh ∧ K ≤ F.rh) (t : Fix3 → Thr) : CstB6 Cf D (FH.PC.cstD Cf 256 K Cn) t := by
  refine ⟨256, le_rfl, fun F hF hτ => ?_⟩
  obtain ⟨Cv, v1, h⟩ := FH.PC.cstB_ex Cf D (Cv := 256) (by norm_num) (by norm_num) k1 n0 hr t
  obtain ⟨C4, h4, h⟩ := h F hF hτ
  refine ⟨max (Cf 256) 1, le_max_left _ _, fun q hq => ⟨?_, hn⟩⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h q hq
  exact ⟨⟨h1, rfl, rfl⟩, h4⟩
/-- NAMED: C.11(d), the prefix does not depend on the torus -/
def CanB6 (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ), 0 ≤ g → g ≤ 1 →
  ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q k ≤ d → 200 * FHG.Rj F q k ≤ J → prefTB D b cst F q μ m d J k y g = prefB D b cst F q μ m k y g
/-- NAMED: (LC_k) of Part G gives (LC_k) of the path model `pmC` for the mark lists of primitives (Lemma B.2) -/
def LCbr6 (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, LCr (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl Clow
/-- the constant of (C5) -/
def c5 : ℝ := 14 + 33282 * 7
set_option maxHeartbeats 4000000 in
/-- **C.1, C.2 and Input C.0**: the former `inpB`, proved up to `KerJ`, `AdmJ` -/
theorem inpC {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (hK : KerJ) (hA : AdmJ) : ∃ t2 : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t1 F) → q.Ok F (t2 F) →
    ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
      let P := Pm' D F q μ m; let c := cq cst F q; let F₀ := famC (F0B b q.ε P hor d J c.κ g)
      Mod6 (pmC d J P hor) (mGB d J) KiB (Spn F₀) g agB c c5 q.R₀ ∧ In5 (M := pmC d J P hor) (mGB d J) agB c (c.lam q.R₀ 0) 14 F₀ := by
  classical
  obtain ⟨cc, c0, hB⟩ := BLe_exp hD b
  obtain ⟨e1, e1p, hs⟩ := FH.HX.Ex.sub_bd hD (fun _ _ _ _ _ _ => fun _ _ _ => 0)
  obtain ⟨Cv, hv, h1⟩ := h1
  have t0 := hD.τpos
  let AA : Cst → ℝ := fun c => 66 * c.κ + Real.log ((1 + D.τ) / cc)
  refine ⟨fun F => ⟨0, fun a b' r e => max 3000 (if h : (cst F a b' r e).Ok then (eth _ h 6 (AA (cst F a b' r e))).choose else 0), e1, e1p⟩, fun F hF hτ q hq hq2 μ m S i g hS hi hsu g0 g1 d J _ _ hor ed eJ hd hJ => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok, cv, c4⟩, e2, e3, -⟩, cn⟩ := h1 q hq
  intro P c F₀
  have R3 : 3000 ≤ q.R₀ := (le_max_left _ _).trans hq2.R.2
  have hk0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  have hys : c.ys ≤ 1 / 8 := ok.s.2.2
  have hF' := (Adm3.ok hF)
  have gp := hF'.gpos
  have Λ1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine hq.e0.2.1.trans ?_
    have a : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-(3:ℝ)) := Real.exp_le_exp.2 (by nlinarith)
    have b := Real.add_one_le_exp (3:ℝ)
    have e : Real.exp (-(3:ℝ)) ≤ 1 / 4 := by rw [Real.exp_neg, inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact a.trans e
  have mu : |μ| ≤ 1 / 2 := by
    have a : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * S ^ (-F.δμ) := hi
    have b : S ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS (by unfold Fix3.δμ; linarith)
    nlinarith [hq.e0.1]
  have mm : |m| ≤ 3 := hs q.ε hq.e.1 hq2.e.2.2.2 μ m mu hsu.1
  have Pτ : P.τ = D.τ := hτ
  have Pμ : P.μ = μ := rfl
  have Pν : P.ν = 2 * m := rfl
  have nu : |P.ν| ≤ 6 := by rw [Pν, abs_mul, abs_two]; linarith
  have ri : 1 ≤ FHG.Rj F q i := by unfold FHG.Rj; exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hF'.s.2.1.le)
  have d4 : 4 ≤ d := by have : (4:ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have hcC : cC2 P ≤ c.Cn := by
    refine le_trans ?_ cn
    unfold cC2 cnD; rw [Pτ, Pμ]
    have : D.τ * |μ| ≤ D.τ * (1 / 2) := mul_le_mul_of_nonneg_left mu t0.le
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num); linarith
  have hcW : cW P ≤ c5 := by unfold cW c5; linarith
  have rp := hF'.x.g11
  have th : 0 ≤ P.θ₁ := by have a : 0 < F.X.P₀.σ := rp.1; have b : 50 * F.X.P₀.σ < F.X.P₀.θ₁ := rp.2.2.2.2.1; show 0 ≤ F.X.P₀.θ₁; linarith
  have lp : 0 ≤ c.lam q.R₀ 0 := by
    have R1 : (1:ℝ) ≤ q.R₀ := by linarith
    unfold Cst.lam
    rw [(lam_tail ok R1 0).tsum_eq]; unfold Cst.Rj
    have h1 : 0 ≤ Real.log (2 * (q.R₀ * c.ϱ ^ 0)) := Real.log_nonneg (by rw [pow_zero]; linarith)
    have h2 : 0 ≤ Real.log c.ϱ := Real.log_nonneg (by linarith [ok.r.1])
    have h3 : 0 ≤ c.CP := by linarith [ok.P]
    have h4 := Real.rpow_nonneg (by linarith : 0 ≤ q.R₀) c.ν
    positivity
  have he : q.ε ≤ cc * Real.exp (-(6 * c.lam q.R₀ 0 + 66 * c.κ)) / (1 + D.τ) := by
    have r := (le_max_right _ _).trans hq2.R.2
    have r' : (eth c ok 6 (AA c)).choose ≤ q.R₀ := by
      have e : (if h : (cst F q.Df q.Λ q.r₀ q.ε₀).Ok then (eth _ h 6 (AA (cst F q.Df q.Λ q.r₀ q.ε₀))).choose else 0) = (eth c ok 6 (AA c)).choose := dif_pos ok
      rw [← e]; exact r
    have k := (eth c ok 6 (AA c)).choose_spec.2 q.R₀ r'
    refine hq.e.2.2.1.trans ?_
    have x : 0 < (1 + D.τ) / cc := by positivity
    calc Real.exp (-q.R₀) ≤ Real.exp (-(6 * c.lam q.R₀ 0 + 66 * c.κ) - Real.log ((1 + D.τ) / cc)) := Real.exp_le_exp.2 (by simp only [AA] at k; linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log x]; field_simp
  have hBL := hB c (c.lam q.R₀ 0) D.τ hk0 lp t0.le q.ε hq.e.1 he P (by rw [Pτ, Pμ, abs_mul, abs_of_pos t0]; nlinarith) hor d J ed d4 g
  refine ⟨{ rate := ⟨g0, g1⟩, crude := crudeC (by rw [Pτ]; exact t0.le) hor g0 g1 (fun X G h => spn_bal hD b q.ε P hor c.κ g X G h) hcC hys, geo := geoC P hor (by rw [cv]; exact hv) R3 gp.le th, bgeo := bgeoC P hor, balg := balgC P hor, bconn := bconnC P hor, den := denC P hor hcW, ms := ms6C P hor g, loc := locC P hor g, gx := gxC P hor (by rw [cv]; linarith), lx := lxC P hor g, mx := ⟨mG_un, mG_has, hK P hor g g0 g1 d J, hA P hor g g0 g1 d J, fun Q G e => kerC_fin P g Q.1 (len_lt Q) G e⟩ }, in5C hD b hq.e.1 P hor ed d4 c hk0 hys g _ hBL⟩
omit [FHGR.U.Item3] in
lemma Mod6.lw {M : PM} {mG : MeasurableSpace (ML M)} {Ki} {ok} {g : ℝ} {agree} {c : Cst} {C₅ R₁ : ℝ} (md : Mod6 M mG Ki ok g agree c C₅ R₁) (Cl : ℝ) : Mod6 M mG Ki ok g agree { c with Clow := Cl } C₅ R₁ :=
  ⟨md.rate, md.crude, md.geo, md.bgeo, md.balg, md.bconn, md.den, md.ms, md.loc, md.gx, md.lx, md.mx⟩
omit [FHGR.U.Item3] in
lemma In5.lw {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {agree} {c : Cst} {R Cr : ℝ} {F₀ : Fam M g} (h : In5 mG agree c (c.lam R 0) Cr F₀) (Cl : ℝ) : In5 mG agree { c with Clow := Cl } (Cst.lam { c with Clow := Cl } R 0) Cr F₀ := ⟨h.ok, h.flag, h.size, h.B⟩
set_option maxHeartbeats 4000000 in
omit [FHGR.U.Item3] in
/-- **Proposition C.10 for the definite prefix**; no hypothesis C.10 -/
theorem c10_B6 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → KerJ → AdmJ → CanB6 D b cst t3 → LCbr6 D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (prefB D b cst)) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 hK hA h3 h4 => c10T_of2 ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 hK hA
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  set C₄₀ := Cf Cv
  intro Clow hCl F hF hτ
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  refine ⟨4 * 211 ^ 12 * F.rh ^ 12 * C4, fun a b' r e => if 0 < (cst F a b' r e).cs then (cst F a b' r e).cs else 1, fun a b r e => by dsimp only; split_ifs with h <;> [exact h; exact one_pos],
    (((t1 F).sup (t2 F)).sup ((t3 F).sup (t4 F))).sup ⟨0, fun a b r e => R (cst F a b r e), 1, one_pos⟩, fun q hq μ m S i g y hS hi hs g0 g1 hy hl => ?_⟩
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, hCl.le, c1.pos.2.2⟩⟩, c2, by show C₄₀ ≤ c.C4; rw [c3]; exact h4'⟩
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
  have lcp := h4 Clow hCl F hF hτ q hq.left.right.right μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega)) hl
  have rep : ∀ k ≤ i + 1, ∀ y' : FHG.Fld, y'.hor = y.hor → ‖FH.W.cx y'‖ ≤ (cq cst F q).del q.R₀ k → ∀ X h mk, prefB D b cst F q μ m k y' g X h mk = prefTB D b cst F q μ m n n k y' g X h mk :=
    fun k hk y' hy' hn' X h mk => by rw [h3 F hF hτ q hq.left.right.left μ m k y' g g0 g1 hn' n n n2 n2 (mo k hk) (mo k hk)]
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have rh1 : 1 ≤ F.rh := by rw [← e1]; linarith [c1.r.1]
  have rs : FHG.Rj F q (i + 1) = F.rh * FHG.Rj F q i := by unfold FHG.Rj; rw [pow_succ]; ring
  have ne0 : ∀ a, ((famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g)).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC n n (Pm' D F q μ m) y.hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (n : ℝ) (n : ℝ)
    rw [eR, min_self]; refine le_trans ?_ n1; rw [rs]
    nlinarith
  have pre := H q.R₀ hR (pmC n n (Pm' D F q μ m) y.hor) (mGB n n) KiB g agB (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g))) i (md.lw Clow) (spn_ok _ ne0) (inp.lw Clow) (spn_lok _) per (fun k hk => by rw [stage_low]; exact lcp k hk)
  have pr : ∀ k ≤ i + 1, Pre5 (mGB n n) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g))) agB c q.R₀ k (stB D b cst F q μ m n n y.hor g k).1 (stB D b cst F q μ m n n y.hor g k).2 := fun k hk => by
    have := pre k hk; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
  have hy' : ‖FH.W.cx y‖ ≤ c.del q.R₀ (i + 1) := by
    refine (FHGR.U.R3.cx_le y).trans (hy.trans (le_of_eq ?_))
    show (if 0 < c.cs then c.cs else 1) / _ = c.cs / _
    rw [if_pos c1.s.1, eR]
  have C41 : 1 ≤ c.C4 := c1.pos.2.2.2.2
  have K0 : 0 ≤ c.C4 * c.Rj q.R₀ i ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i)) := by rw [eR]; positivity
  refine ⟨fun X => if fits n n X then (AB D b cst F q μ m n n y.hor g i (img n n X)).toReal else 0, fun X h mk => ?_, fun z T hT => ?_⟩
  · rw [FH.P.modelP_pref hs, FH.P.modelP_pref hs, rep (i + 1) le_rfl y rfl hy' X h mk, rep i (Nat.le_succ i) y rfl (hy'.trans (FH.BR.del_anti c1 R1 i)) X h mk]
    unfold prefTB
    by_cases h0 : g = 0 ∧ pinIn X h
    · rw [if_pos h0, if_pos h0, sub_self, abs_zero]; dsimp only; split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    rw [if_neg h0, if_neg h0]
    by_cases hf : fits n n X
    · dsimp only; rw [if_pos hf, if_pos hf, if_pos hf]
      exact valB_diff c1 R1 (pr i (Nat.le_succ i)) (pr (i + 1) le_rfl) hy' ((hf.1.image _).image _) _ _
    · dsimp only; rw [if_neg hf, if_neg hf, if_neg hf, sub_self, abs_zero]
  · refine (fib_sum (pr (i + 1) le_rfl) K0 (n := n) le_rfl le_rfl z T hT).trans ?_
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
    rw [← hcdef, eR, e15, c3]
    have C40 : 0 ≤ C4 := by rw [← c3]; linarith
    calc 4 * (1 + (n:ℝ)) ^ 12 * (C4 * r ^ 9 * Real.exp (-(c.lam q.R₀ i * 2 ^ i))) ≤ 4 * (211 * F.rh * r) ^ 12 * (C4 * r ^ 9 * (Real.exp (-(r ^ F.νt)) * (r ^ 6)⁻¹)) := by gcongr
      _ = _ := by field_simp
end main
end FH.R6
#print axioms FH.R6.c10_B6
#print axioms FH.R6.inpC
#print axioms FH.R6.cstB6_ex
