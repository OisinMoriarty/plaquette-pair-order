/-
FH.RZ_Stage: the state at every stage k <= i+1 of the actual prefix, on the retained histories (simple clocks, no free pin at g = 0),
from the restricted bridge. The full histories carry no lower bound (LC) here, so Pre5 and Mod6 are stated on the submodel only;
the represented partition function is that of the full model (Cover.zrep).
-/
import FH.Clip_NP_Spin_S1
import FH.TR9_Torus
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open scoped ENNReal NNReal
noncomputable section
namespace FH.RZ
open FH.HY FH.RiskH.NP
open FH.PF hiding Cm

/-- the state of FH.TR9.St on the retained histories -/
structure St {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (c : Cst) (R₀ : ℝ) (k : ℕ) (U : Pot (pmC d J P hor)) (Fm : Fam (pmC d J P hor) g) : Prop where
  hc : c.Ok
  h1 : 1 ≤ R₀
  h2 : 2 * c.C4 ≤ R₀
  md : FH.R6.Mod6 (General.model g d J P hor) (mGB d J) (Part.moves (pmC d J P hor) (General.chosen g d J) KiB) (Spn (M:=pmC d J P hor) (famC (F0B b ε P hor d J c.κ g))) g (Part.agrees (pmC d J P hor) (General.chosen g d J) agB) c c5 R₀
  m5 : FH.PF.Md5 (General.model g d J P hor) (mGB d J) g (Part.agrees (pmC d J P hor) (General.chosen g d J) agB) c.ys
  ok : FH.PB.OkC (M:=General.model g d J P hor) (Spn (M:=pmC d J P hor) (famC (F0B b ε P hor d J c.κ g)))
  pr : FH.R6.CN.Pre5 (M:=General.model g d J P hor) (mGB d J) (Spn (M:=pmC d J P hor) (famC (F0B b ε P hor d J c.κ g))) (Part.agrees (pmC d J P hor) (General.chosen g d J) agB) c R₀ k (Part.pot (General.chosen g d J) U) (Part.fam (General.chosen g d J) Fm)
  ne : ∀ a, (U.sup a).Nonempty
  tr : ∀ y : C.Fld, ‖y‖ ≤ c.del R₀ k → Zrep (Part.pot (General.chosen g d J) U) (Part.fam (General.chosen g d J) Fm) y = Zrep (Pot.zero (pmC d J P hor)) (famC (F0B b ε P hor d J c.κ g)) y

set_option maxHeartbeats 3000000 in
theorem stK : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.RiskH.NP.SimplePath.Paired D b cst rk t4 → ∀ Clow > 0, ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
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
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, _e2, -, -, -⟩, -⟩ := h1 q hq.left.left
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
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC d J (Pm' D F q μ m) hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (d : ℝ) (J : ℝ)
    rw [eR]; exact le_min hd hJ
  have h69 : 69984 * (lw c).Cv ^ 2 ≤ (lw c).C4 := by show 69984 * c.Cv ^ 2 ≤ c.C4; rw [c2, c3]; exact (le_max_right _ _).trans h4'
  have m5 := md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) hor g0 g1 c1.s.2.2
  have cov := General.cover g d J (Pm' D F q μ m) hor
  have p := Spin.start (A:=Clow+1) (i:=i) g0 md inp c1 hG.1 th h69 m5 (H q.R₀ hR) per lcp
  have hN : ∀ a, ((stB D b cst F q μ m d J hor g k).1.sup a).Nonempty := FH.PF.CN.stage_ne md c1 R1 _ k
  have pp := p.pre hki
  have tt := fun y hy => p.trace hki y hy
  rw [cov.stage] at pp
  simp only [cov.stage,Spin.zero cov] at tt
  exact ⟨c1,R1,th.h2,p.md,p.m5,p.ko,pp,hN,tt⟩
#print axioms stK
end FH.RZ
