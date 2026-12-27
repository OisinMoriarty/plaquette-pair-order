/-
The S1 spin estimate for the ordinary prefix from the retained paired path.
-/
import FH.Clip_NP_Spin_Start
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open scoped ENNReal NNReal
noncomputable section
namespace FH.RiskH.NP.Spin
open FH.HY
open FH.PF hiding Cm
set_option maxHeartbeats 2500000 in
theorem S1_B6 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (_hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → SimplePath.Paired D b cst rk t4 → ∀ Clow > 0, ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S : ℝ) (i : ℕ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → |μ| ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k 0 (q.Λ + 1) 1 Clow) →
    ∀ k ≤ i + 1, ∀ hor : Bool, TopR (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0))) 0 (stB D b cst F q μ m d J hor 0 k).1 (cq cst F q).r₀ ((cq cst F q).Rj q.R₀ (k - 1)) (cq cst F q).Ccl (cq cst F q).ccl →
    ∀ h : ℝ, |h| ≤ (cq cst F q).del q.R₀ k / 2 → h ^ 2 ≤ 1 / 4 → ∃ Z : ℝ, 0 < Z ∧
      ‖Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0)) 0 - Z‖ ≤ Z * (Real.exp (Fintype.card (RC d J) * Real.exp (-((cq cst F q).lam q.R₀ k * 2 ^ k))) - 1) ∧
      ‖Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0)) (e3 (Complex.I * h))‖ ≤ Z * Real.exp ((1 / 2 + 2 * (Cm D.τ + 2)) * h ^ 2 * Fintype.card (RC d J) + Fintype.card (RC d J) * Real.exp (-((cq cst F q).lam q.R₀ k * 2 ^ k))) := by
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
  let E2 : FH.C.Cst → ℝ := fun c => if h : c.Ok then (e2_small h 1 one_pos).choose else 0
  let T : FH.C.Cst → ℝ := fun c => max (2 * c.C4) (max (2 * |c5|) (3 * (8 * |c5| * (Csh (lw c) + 1) + 16 * c.Cv)))
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ((t4 F).sup ⟨0, fun a b r e => max (max (R (cst F a b r e)) (T (cst F a b r e))) (E2 (cst F a b r e)), 1, one_pos⟩), fun F hF hτ q hq μ m S i hS hi hs hμ1 d J _ _ ed eJ hd hJ hl k hki hor hTop h hh hh2 => ?_⟩
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, _e2, -, -, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show Cf Cv ≤ c.C4; rw [c3]; exact (le_max_left _ _).trans h4'⟩
  have g0 : (0:ℝ) ≤ 0 := le_rfl
  have g1 : (0:ℝ) ≤ 1 := zero_le_one
  have hRT0 : max (max (R c) (T c)) (E2 c) ≤ q.R₀ := hq.right.right.R.2
  have hRT := (le_max_left _ _).trans hRT0
  have hE2 := (le_max_right _ _).trans hRT0
  have eE2 : E2 c = (e2_small c1 1 one_pos).choose := dif_pos c1
  rw [eE2] at hE2
  have e2le := (e2_small c1 1 one_pos).choose_spec.2 q.R₀ hE2 k
  have hR : R c ≤ q.R₀ := (le_max_left _ _).trans hRT
  have hT := (le_max_right _ _).trans hRT
  have hR' : R c = (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have th : Th (lw c) c5 q.R₀ := ⟨R1, (le_max_left _ _).trans hT, (le_max_left _ _).trans ((le_max_right _ _).trans hT), (le_max_right _ _).trans ((le_max_right _ _).trans hT)⟩
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S i 0 hS hi hs g0 g1 d J hor ed eJ hd hJ
  have lcp := h4 Clow hCl F hF hτ q hq.right.left (hLC F hF hτ q hq.left.left) μ m S i 0 hS hi hs g0 g1 d J hor ed eJ hd hJ hl
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC d J (Pm' D F q μ m) hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (d : ℝ) (J : ℝ)
    rw [eR]; exact le_min hd hJ
  have h69 : 69984 * (lw c).Cv ^ 2 ≤ (lw c).C4 := by show 69984 * c.Cv ^ 2 ≤ c.C4; rw [c2, c3]; exact (le_max_right _ _).trans h4'
  have m5 := md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) hor g0 g1 c1.s.2.2
  have cov := General.cover 0 d J (Pm' D F q μ m) hor
  have p := Spin.start (A:=Clow+1) (i:=i) g0 md inp c1 hG.1 th h69 m5 (H q.R₀ hR) per lcp
  have τ0 : 0 ≤ (Pm' D F q μ m).τ := (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ)
  have V : (Fintype.card (RC d J) : ℝ) = 4 * (d ^ 2 * J) := by
    show ((Fintype.card ((Pl d × Fin J) × Option (Fin 3)) : ℕ) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; push_cast; ring
  have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  have eτ : (Pm' D F q μ m).τ = D.τ := hτ
  have Cm0 : 0 ≤ Cm D.τ := by unfold Cm; have := hD.τpos; positivity
  obtain ⟨Z,z0,z1,z2⟩ := Spin.one (C:=Cm D.τ) (K:=fun ω => KK ω.1) cov p hki hTop (fun ω => w_0 (J := J) _ hor ω.1) (KK_m.comp measurable_subtype_coe)
    (fun G => (mom_all (d := d) (J := J) τ0 (show |(Pm' D F q μ m).μ| ≤ 1 from hμ1) g0 g1 G).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      show Cm (Pm' D F q μ m).τ * (d ^ 2 * J) ≤ Cm D.τ * (Fintype.card (RC d J) : ℝ)
      rw [V, eτ]; exact mul_le_mul_of_nonneg_left (by linarith) Cm0))))
    (static_low (d := d) (J := J) _ 0) hh hh2 fun ω => w_ih (J := J) _ hor h ω.1
  refine ⟨Z, z0, z1, z2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (add_le_add_right ?_ _)) z0.le)⟩
  have v0 : (0:ℝ) ≤ h ^ 2 * Fintype.card (RC d J) := by positivity
  have := mul_le_mul_of_nonneg_right e2le v0
  show e2S c q.R₀ k * h ^ 2 * (Fintype.card (RC d J) : ℝ) / 2 + 2 * h ^ 2 * ((Cm D.τ + 2) * (Fintype.card (RC d J) : ℝ)) ≤ _
  nlinarith


end FH.RiskH.NP.Spin
#print axioms FH.RiskH.NP.Spin.S1_B6
