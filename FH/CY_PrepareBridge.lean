/-
Uniform choice of the paired-construction threshold from the C.10 data.
-/
import FH.CY_Bridge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

theorem cheap (hD : D₀.Good) (hF : Adm3 F) (hτ : F.X.P₀.τ = D₀.τ) :
    ∃ e1 > 0, ∀ {t : Thr} {q : Par}, q.Ok F t → q.ε ≤ e1 →
      ∀ μ m S, 1 ≤ S → InI (source b cst) F q S μ → FHG.Sub (source b cst) q.ε μ m →
      cC2 (Pm' D₀ F q μ m) ≤ cnD D₀ := by
  obtain ⟨e1,e1p,hs⟩ := FH.HX.Ex.sub_bd hD (fun _ _ _ _ _ _ => fun _ _ _ => 0)
  refine ⟨e1,e1p,fun {t q} hq he μ m S hS hi hsu => ?_⟩
  have Λ1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine hq.e0.2.1.trans ?_
    have a : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-(3:ℝ)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have b := Real.add_one_le_exp (3:ℝ)
    refine a.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have mu : |μ| ≤ 1 / 2 := by
    have a : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * S ^ (-F.δμ) := hi
    have b : S ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS
      (by unfold Fix3.δμ; linarith [hF.ok.gpos])
    nlinarith [hq.e0.1]
  have mm : |m| ≤ 3 := hs q.ε hq.e.1 he μ m mu hsu.1
  let P := Pm' D₀ F q μ m
  have Pτ : P.τ = D₀.τ := hτ
  have Pμ : P.μ = μ := rfl
  have nu : |P.ν| ≤ 6 := by change |2*m| ≤ _; rw [abs_mul,abs_two];linarith
  change cC2 P ≤ _
  unfold cC2 cnD
  rw [Pτ,Pμ]
  have h : D₀.τ * |μ| ≤ D₀.τ * (1 / 2) := mul_le_mul_of_nonneg_left mu hD.τpos.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

set_option maxHeartbeats 2500000 in
theorem bridge (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : LCbrS D₀ b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D₀.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → Bridge rk b cst Cl F q := by
  obtain ⟨t2,h2⟩ := R6.inpC (b:=b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  obtain ⟨e1,e1p,hs⟩ := cheap (b:=b) (cst:=cst) hD hF hτ
  refine ⟨(((t1 F).sup (t2 F)).sup (t4 F)).sup
    ⟨0,fun a l r e => minimum (Cl+1) (cst F a l r e),e1,e1p⟩, fun q hq => ?_⟩
  obtain ⟨⟨⟨c1,c2,c3⟩,eq,_,_,_,_⟩,cn⟩ := h1 q hq.left.left.left
  set c := cq cst F q
  have c4 : 69984*c.Cv^2 ≤ c.C4 := by rw [c2,c3];exact h4'
  have r := prepare (A:=Cl+1) (by positivity) c1 c4 hq.right.R.2
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold Cst.Rj FHG.Rj;rw [eq]
  refine ⟨r,eR,fun μ m S hS hi hsu => (hs hq hq.right.e.2.2.2 μ m S hS hi hsu).trans cn,?_⟩
  intro μ m S i g hS hi hsu g0 g1 hl n _ ed hn f hy
  obtain ⟨md,inp⟩ := h2 F hF hτ q hq.left.left.left hq.left.left.right
    μ m S i g hS hi hsu g0 g1 n n f.hor ed ed hn hn
  have lcp := h4 Cl hCl F hF hτ q hq.left.right (hLC F hF hτ q hq.left.left.left)
    μ m S i g hS hi hsu g0 g1 n n f.hor ed ed hn hn (fun l h => FH.R5.lc2_of (hl l h))
  let P := Pm' D₀ F q μ m
  have per : 200*c.Rj q.R₀ i ≤ (pmC n n P f.hor).per := by
    change _ ≤ min (n:ℝ) (n:ℝ)
    rwa [eR,min_self]
  have ncard : (Fintype.card (pmC n n P f.hor).Cell:ℝ) ≤ 4*(n:ℝ)^3 := by
    show (Fintype.card ((Pl n × Fin n) × Option (Fin 3)):ℝ) ≤ _
    simp only [Pl,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
    push_cast
    exact le_of_eq (by ring)
  exact r.single (D:=model n n P f.hor) md inp
    (fun X G h => R6.spn_bal hD b q.ε P f.hor c.κ g X G h) per lcp hy
    (by rw [eR]; linarith [Nat.cast_nonneg (α:=ℝ) n]) ncard

#print axioms bridge
end FH.CY
