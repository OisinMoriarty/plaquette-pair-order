/-
FH.CN_OutB: **the corrected bridge `LCbrS`** in place of `LCbr6` (FH.R6_OutB), and Proposition C.10 for the definite prefix from it (`c10_B6S`).
Changes against `LCbr6`: (1) (C12) only for mark lists separated from the flags (`LCrS`, FH.CN_Sep); without this the statement contradicts itself for large radii (`not_LCbr6`, from FH.CN_Flag); (2) the constants of `cst` are tied to those of the hypothesis (`CstLC`:
`Λ+2 ≤ C_cl`, `c_cl ≤ 1`, `P.K ≤ K`; in `CstB6` they are not, and `LCbr6` speaks about every `cst`); such a `cst` exists: `cstS_ok`; (3) `C_low + 1` instead of `C_low`, since `U[Q]` contains functions that meet the refined cells of `Q` only, so the two
partition functions differ by a factor `e^{o(s^3)}`. NAMED and not proved: `CanB6`, `LCbrS`. No axioms, no `sorry`.
-/
import FH.R6_OutB
import FH.SY_Ker
import FH.SY_Adm
import FH.CN_C10
import FH.CN_Flag
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB 
open FHG hiding Fld C17
open FH.R5 (c10T_of2 Mx)
open FH.R6.CN (LCrS LokS StartS)
/-- labels without flags are separated -/
theorem spn_lokS {M : PM} {g : ℝ} (F₀ : Fam M g) (h : ∀ a, IsEmpty (F₀.lab a).nF) (a) : LokS (Spn F₀) (F₀.lab a) :=
  ⟨spn_lok F₀ a, fun _ _ _ _ _ _ i => ((h a).false i).elim⟩
section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3 LC2 C10T2)
/-- the constants of (C12) in `cst`: with room against those of (LC) in Part G -/
def CstLC (D : Local) (cst : CstF) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K
/-- `cstD` with `C_cl = Λ + 2` -/
def cstS (Cf : ℝ → ℝ) (Cv K Cn : ℝ) : CstF := fun F _ Λ r e =>
  { κ := max (Λ + 2) 0 + 1, c₀ := 1 / 2, ϱ := F.rh, ν := F.νt, Mt := F.M, CP := 200, Cv := Cv, K := K, Cn := Cn, Clow := 0, Ccl := Λ + 2, ccl := 1, cs := 1 / 8, ys := 1 / 8, C4 := max (Cf Cv) 1, r₀ := r, ε₀ := e }
/-- **such constants exist** (`K` is any number `≥ 1` with `P.K ≤ K ≤ ϱ` for the class, as in `cstB6_ex`) -/
theorem cstS_ok (Cf : ℝ → ℝ) (D : Local) {K Cn : ℝ} (k1 : 1 ≤ K) (n0 : 0 ≤ Cn) (hn : cnD D ≤ Cn) (hr : ∀ F : Fix3, Adm3 F → 26800 ≤ F.rh ∧ K ≤ F.rh ∧ F.X.P₀.K ≤ K) (t : Fix3 → Thr) :
    CstB6 Cf D (cstS Cf 256 K Cn) t ∧ CstLC D (cstS Cf 256 K Cn) t := by
  refine ⟨⟨256, le_rfl, fun F hF hτ => ⟨max (Cf 256) 1, le_max_left _ _, fun q hq => ?_⟩⟩, fun F hF hτ q hq => ⟨le_rfl, le_rfl, (hr F hF).2.2⟩⟩
  obtain ⟨Cv, v1, h⟩ := FH.PC.cstB_ex Cf D (Cv := 256) (by norm_num) (by norm_num) k1 n0 (fun F hF => ⟨(hr F hF).1, (hr F hF).2.1⟩) t
  obtain ⟨C4, h4, h⟩ := h F hF hτ
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := h q hq
  exact ⟨⟨⟨⟨h1.c0, le_rfl, by norm_num [cq, cstS], h1.K1, h1.r, h1.n, h1.P, h1.s, h1.pos⟩, rfl, rfl⟩, h4⟩, hn⟩
/-- NAMED, the corrected Lemma B.2 bridge: (LC_k) of Part G gives the corrected (LC_k) of `pmC` -/
def LCbrS (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k g (q.Λ + 1) 1 Clow) → ∀ k ≤ i, LCrS (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g
      ((cq cst F q).Rj q.R₀ k) (stB D b cst F q μ m d J hor g k).1 (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl (Clow + 1)
/-- **a wire through a flag** at stage 0: parameters in the scope of `LCbr6` for which (LC_0) of Part G holds, and an admissible cube with a mark list `G` of primitives that contains a line of edges through the ball of a flag of radius `r`, has fewer than
`c_cl r^{3/2}/(C_cl+a)` edges and costs at most `e^{-a k(G)}` in the kernel. A list with about `C r` edges and unit costs `O(1)` qualifies as soon as `√r > C (C_cl+a)/c_cl`; radii up to `s/K` with `s ≥ R_0` are allowed, `C, C_cl, a` do not depend on `R_0`. -/
def Wire (D : Local) (b : SBas D) (cst : CstF) (rk : FHG.RankRule) (t : Fix3 → Thr) : Prop := ∃ Clow : ℝ, 0 < Clow ∧ ∃ F : Fix3, Adm3 F ∧ F.X.P₀.τ = D.τ ∧ ∃ q : Par, q.Ok F (t F) ∧ ∃ μ m S g : ℝ, 1 ≤ S ∧ InI (FH.P.modelP0 D) F q S μ ∧ FHG.Sub (FH.P.modelP0 D) q.ε μ m ∧ 0 ≤ g ∧ g ≤ 1 ∧
  ∃ (d J : ℕ) (_ : NeZero d) (_ : NeZero J) (hor : Bool), Even d ∧ Even J ∧ 200 * FHG.Rj F q 0 ≤ d ∧ 200 * FHG.Rj F q 0 ≤ J ∧ LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m 0 g (q.Λ + 1) 1 Clow ∧
    let P := Pm' D F q μ m; let c := cq cst F q; let M := pmC d J P hor
    ∃ (Q : CbB d J) (e : ExB d J) (G : Finset (MkB d J)) (a : ℝ × ℝ × ℝ) (r : ℝ) (x : Pl d) (w : ℝ), c.Rj q.R₀ 0 ≤ Q.1.s ∧ Q.1.s ≤ 2 * c.Rj q.R₀ 0 ∧ M.adm g Q e ∧ Spn (famC (F0B b q.ε P hor d J c.κ g)) (M.cells Q) G ∧
      (∀ z ∈ G, z.cell ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z.cell) ∧ c.r₀ ≤ r ∧ r ≤ Q.1.s / c.K ∧ 3000 ≤ r ∧ 200 * r ≤ min (d : ℝ) J ∧
      (∀ z ∈ Bl (d := d) (J := J) a (16 * r), z ∈ cls' (d := d) (J := J) Q.1 ∧ Q.1.s / 6 ≤ dep Q.1 z) ∧ Col G a r x ∧
      FHG.er (Real.exp (-(w * M.kE G))) * M.ker g Q ∅ e Set.univ ≤ M.ker g Q G e Set.univ ∧ (c.Ccl + w) * M.kE G < c.ccl * r ^ (3 / 2 : ℝ)
/-- **`LCbr6` is false if a wire can run through a flag** -/
theorem not_LCbr6 {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t : Fix3 → Thr} (h : Wire D b cst rk t) : ¬ LCbr6 D b cst rk t := by
  obtain ⟨Clow, hC, F, hF, hτ, q, hq, μ, m, S, g, hS, hi, hs, g0, g1, d, J, _, _, hor, ed, eJ, hd, hJ, lc, Q, e, G, a, r, x, w, h1, h2, ha, ho, hG, r0, r1, h3, hp, hB, hc, hu, hlt⟩ := h
  intro H
  have H0 := H Clow hC F hF hτ q hq μ m S 0 g hS hi hs g0 g1 d J hor ed eJ hd hJ (fun k hk => (Nat.le_zero.1 hk).symm ▸ lc) 0 le_rfl
  have on0 : ∀ X y ω G, (Pot.zero (pmC d J (Pm' D F q μ m) hor)).on X y ω G = 0 := fun X y ω G => by simp [Pot.on, Pot.zero]
  have fin : IsFiniteMeasure ((pmC d J (Pm' D F q μ m) hor).ker g Q ∅ e) := kerC_fin _ g Q.1 (len_lt Q) ∅ e
  have H1 : LCr (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g))) g ((cq cst F q).Rj q.R₀ 0) (Pot.zero _) (cq cst F q).r₀ (cq cst F q).K (cq cst F q).Ccl (cq cst F q).ccl Clow := H0
  have := C12_col _ hor g H1 h1 h2 ha ho hG r0 r1 h3 hp hB hc (b := w) (by
    simp only [on0, Complex.zero_re, Real.exp_zero, FHG.er, ENNReal.ofReal_one, lintegral_one]; exact measure_ne_top _ _) (by
    simp only [on0, Complex.zero_re, Real.exp_zero]; simpa [FHG.er] using hu)
  exact absurd hlt (not_lt.2 this)
set_option maxHeartbeats 4000000 in
omit [FHGR.U.Item3] in
/-- **Proposition C.10 for the definite prefix**; no hypothesis C.10; with the corrected bridge `LCbrS` -/
theorem c10_B6S : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → CanB6 D b cst t3 → LCbrS D b cst rk t4 → FHGR.U.W.C10T rk (FH.P.modelP D (prefB D b cst)) := by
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
  have ne0 : ∀ a, ((famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g)).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC n n (Pm' D F q μ m) y.hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (n : ℝ) (n : ℝ)
    rw [eR, min_self]; refine le_trans ?_ n1; rw [rs]
    nlinarith
  have pre := H q.R₀ hR (pmC n n (Pm' D F q μ m) y.hor) (mGB n n) KiB g agB (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g))) i (md.lw (Clow + 1)) (spn_ok _ ne0) (inp.lw (Clow + 1)) (fun a => spn_lokS _ (fun a => inp.flag a) a) per (fun k hk => by rw [stage_low]; exact lcp k hk)
  have pr : ∀ k ≤ i + 1, Pre5 (mGB n n) (Spn (famC (F0B b q.ε (Pm' D F q μ m) y.hor n n c.κ g))) agB c q.R₀ k (stB D b cst F q μ m n n y.hor g k).1 (stB D b cst F q μ m n n y.hor g k).2 := fun k hk => by
    have := pre k hk; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, fun a => (this.okm a).1⟩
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
end FH.CN
#print axioms FH.CN.cstS_ok
#print axioms FH.CN.not_LCbr6
#print axioms FH.CN.c10_B6S
