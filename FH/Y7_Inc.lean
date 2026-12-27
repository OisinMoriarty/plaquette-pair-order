/-
The linear form of (C23) for one generation, on the same chain and with the same chart
and separated local condition as in the corrected proof of C.10.
-/
import FH.E8_Stage
import FH.Y7_One
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.R6
open FH.C FH.HI FH.PA
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17
open FH.CN
open FH.R6.CN (LCrS LokS StartS)
open FHGR.U (Adm3 LC2)
open FH.E8 (delta A2)
def Increment [FHGR.U.Item3] (rk : FHG.RankRule) (M : FHG.Model) : Prop :=
  ∀ (ε Clow : ℝ), 0 < ε → 0 < Clow → ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr,
  ∀ q : Par, q.Ok F t → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ) (y : FHG.Fld), 1 ≤ S → InI M F q S μ →
    FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 → i < Jd F q S →
    y.nm ≤ Real.log (2+S)^(-11 * F.M) →
    (∀ k ≤ i, FHGR.U.LC rk M F q μ m k g (q.Λ + 1) 1 Clow) →
    ∀ ω mk (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) →
    ∑ X ∈ T, |changeY (fun Y => M.pref F q μ (i+1) Y g) y X ω mk -
         changeY (fun Y => M.pref F q μ i Y g) y X ω mk| ≤
      ε / 2 * (1/2)^i * y.nm

set_option maxHeartbeats 3900000 in
theorem increments : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t3 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → CstLC D cst t1 → CanB6 D b cst t3 → LCbrS D b cst rk t4 → Increment rk (FH.P.modelP D (prefB D b cst)) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.R6.CN.pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨Cf, fun {_ D} hD {b cst rk t1 t3 t4} h1 hLC h3 h4 => ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  set C₄₀ := Cf Cv
  intro ε Clow hε hCl F hF hτ
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow + 1 }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ C₄₀ ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  let threshold (c : Cst) := max (R c) (max (2/c.cs) (2 * A2 c / ε))
  refine ⟨(((t1 F).sup (t2 F)).sup ((t3 F).sup (t4 F))).sup ⟨0, fun a b r e => threshold (cst F a b r e), 1, one_pos⟩,
    fun q hq μ m S i g y hS hi hs g0 g1 hj hy hl ω mk z T hT => ?_⟩
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show C₄₀ ≤ c.C4; rw [c3]; exact h4'⟩
  have th : threshold c ≤ q.R₀ := hq.right.R.2
  have hR : R c ≤ q.R₀ := (le_max_left _ _).trans th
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
  have lcp := h4 Clow hCl F hF hτ q hq.left.right.right (hLC F hF hτ q hq.left.left.left) μ m S i g hS hi hs g0 g1 n n y.hor n2 n2 (mo i (by omega)) (mo i (by omega)) (fun k hk => FH.R5.lc2_of (hl k hk))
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
  set r := FHG.Rj F q i
  have r0 : 0 < r := by linarith
  have nb : 1 + (n:ℝ) ≤ 211 * F.rh * r := by
    have c0 : ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) < 100 * FHG.Rj F q (i + 1) + 1 := Nat.ceil_lt_add_one (by rw [rs]; positivity)
    have e : (n:ℝ) = 2 * ((⌈100 * FHG.Rj F q (i + 1)⌉₊ : ℕ) : ℝ) + 8 := by rw [hn]; unfold sid; push_cast; ring
    have : 1 ≤ F.rh * r := one_le_mul_of_one_le_of_one_le rh1 ri
    rw [e]; rw [rs] at c0 ⊢; linarith
  have st := (max_le_iff.mp (max_le_iff.mp th).2)
  have dl := delta c1 R1 st.1 (Real.log_pos (show 1 < 2 + S by linarith)) i (by rw [eR]; exact FHGR.Rj_lt hj)
  have nn : 1 + (n:ℝ) ≤ 211 * c.ϱ * c.Rj q.R₀ i := by rw [e1,eR]; exact nb
  have rep : ∀ k ≤ i+1, ∀ Z : FHG.Fld, ‖FH.W.cx Z‖ ≤ c.del q.R₀ k →
      prefB D b cst F q μ m k Z g = prefTB D b cst F q μ m n n k Z g :=
    fun k hk Z hZ => (h3 F hF hτ q hq.left.right.left μ m k Z g g0 g1 hZ n n n2 n2 (mo k hk) (mo k hk)).symm
  have eq (k) (Y) := FH.P.modelP_pref hs F k Y g
  simp only [eq]
  exact one (y:=y) c1 R1 (pr i (Nat.le_succ i)) (pr (i+1) le_rfl) nn hε st.2
    (hy.trans dl) rep ω mk z T hT
end FH.Y7
#print axioms FH.Y7.increments
