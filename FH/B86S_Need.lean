/-
FH.B86S_Need. **(H12) for the windows of the actual path: `C86Q.Wire.NeedH9`**.
Hypotheses: D.Good and CstB6 (choice of C4). Nothing on LocalC is used.
-/
import FH.B86T_ClockTorus
import FH.C86Q_Windows
import FH.C86Q_Wire
import FH.W13_Repairs
import FH.CY_PrepareBridge
import FH.CY_Bridge
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace FH.B86S
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.C86Q FH.C86Q.Wire FH.B86T
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)

theorem vary_carried {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {d : ℕ} [NeZero d] (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
    (k n : ℕ) (x : ℕ → ℝ) (hx : ∀ m < n, x m ≤ x (m+1)) (i : Link d) :
    Carried b ε hor d ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) Finset.univ (Set.Ioc ((k:ℝ) + x 0) (k + x n)) := by
  have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hx _ (by omega))
  have out : ∀ (e : Fin n × Fin 3) (u : ℝ), u ∉ Set.Ioc ((k:ℝ) + x 0) (k + x n) → ¬ ((k:ℝ) + x e.1 < u ∧ u ≤ k + x (e.1+1)) := by
    rintro e u hu ⟨h1,h2⟩
    have a := mono 0 e.1 (Nat.zero_le _) e.1.isLt.le
    have b := mono (e.1+1) n e.1.isLt le_rfl
    exact hu ⟨by linarith,by linarith⟩
  refine ⟨measurableSet_Ioc,fun e _ u hu a => ?_,fun e _ u hu v => ?_⟩
  · have := out e u hu
    simp only [Wins.O, win, Wins.vary]
    rw [if_neg this]; simp
  · have := out e u hu
    simp only [Wins.V, win, Wins.vary]
    rw [if_neg this]; simp

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF}

/-- the bound of cC3 before F -/
def cK (D : Local) : ℝ := 16641 * (2 + 10560 * D.τ + (2 * D.τ + 1 + 6))

theorem crude_const (hD : D.Good) {F : Fix3} (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ e1 > 0, ∀ {t : Thr} {q : Par}, q.Ok F t → q.ε ≤ e1 →
      ∀ μ m S, 1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m → |μ| ≤ 1 →
      cC3 (Pm' D F q μ m) ≤ cK D := by
  obtain ⟨e1,e1p,hs⟩ := FH.HX.Ex.sub_bd hD (fun _ _ _ _ _ _ => fun _ _ _ => 0)
  refine ⟨e1,e1p,fun {t q} hq he μ m S hS hi hsu h1 => ?_⟩
  have Λ1 : 1 ≤ q.Λ := (one_le_pow₀ hq.Df.2).trans hq.Λ
  have e4 : q.ε₀ ≤ 1 / 4 := by
    refine hq.e0.2.1.trans ?_
    have a : Real.exp (-(4 * q.Λ ^ 2)) ≤ Real.exp (-(3:ℝ)) := Real.exp_le_exp.2 (by nlinarith)
    have b := Real.add_one_le_exp (3:ℝ)
    refine a.trans ?_
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have mu : |μ| ≤ 1 / 2 := by
    have a : |μ| ≤ 1 * q.ε₀ + 1 * q.ε₀ * S ^ (-F.δμ) := hi
    have b : S ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hS
      (by unfold FHG.Fix3.δμ; linarith [hF.ok.gpos])
    nlinarith [hq.e0.1]
  have mm : |m| ≤ 3 := hs q.ε hq.e.1 he μ m mu hsu.1
  let P := Pm' D F q μ m
  have Pτ : P.τ = D.τ := hτ
  have nu : |P.ν| ≤ 6 := by change |2*m| ≤ _; rw [abs_mul,abs_two];linarith
  change cC3 P ≤ _
  unfold cC3 cK
  rw [Pτ, show P.μ = μ from rfl]
  have h : D.τ * |μ| ≤ D.τ * 1 := mul_le_mul_of_nonneg_left h1 hD.τpos.le
  exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)

set_option maxHeartbeats 1000000 in
/-- **NeedH9 is proved** (with the applied choice of the constants of Part C) -/
theorem needH9 {rk : FHG.RankRule} {t1 : Fix3 → Thr} (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hor : Bool) (W : Coup D b) :
    NeedH9 rk b cst hor W := by
  intro c₀ Cβ _ _ A hA F hF hτ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  obtain ⟨e1,e1p,hs⟩ := crude_const (b := b) (cst := cst) hD hF hτ
  have k0 : 0 ≤ cK D := by have := hD.τpos; unfold cK; positivity
  let good (c : Cst) : Prop := c.Ok ∧ 69984 * c.Cv^2 ≤ c.C4
  have R (c : Cst) (h : good c) := h12T hD b c h.1 h.2 A 8 (cK D) D.τ hA (by norm_num) k0 hD.τpos.le
  let Rm (c : Cst) : ℝ := if h : good c then (R c h).choose else 0
  refine ⟨fun a l r e => if good (cst F a l r e) then h9C (cst F a l r e) A 8 (cK D) else 1,
    fun a l r e => if good (cst F a l r e) then h9e (cst F a l r e) else fun _ => 0,
    (t1 F).sup ⟨0,fun a l r e => Rm (cst F a l r e),e1,e1p⟩,?_,?_,?_⟩
  · intro a l r e
    dsimp only
    split_ifs with h
    · exact h9C_pos _ h.1 _ _ _
    · exact one_pos
  · intro a l r e
    dsimp only
    split_ifs with h
    · exact h9e_lim _ h.1
    · exact tendsto_const_nhds
  intro q
  refine ⟨0,fun ε hq L _ _ μ m n _ h => ?_⟩
  obtain ⟨⟨⟨c1,c2,c3⟩,-⟩,-⟩ := h1 _ hq.left
  have g : good (cq cst F q) := ⟨h.cstOk, by
    have a2 : (cq cst F q).Cv = Cv := c2
    have a3 : (cq cst F q).C4 = C4 := c3
    rw [a2,a3]; exact h4'⟩
  have g' : good (cst F q.Df q.Λ q.r₀ q.ε₀) := g
  have hR : (R _ g').choose ≤ q.R₀ := by
    have := hq.right.R.2
    change Rm (cst F q.Df q.Λ q.r₀ q.ε₀) ≤ q.R₀ at this
    simp only [Rm, dif_pos g'] at this
    exact this
  have key := (R _ g').choose_spec.2 q.R₀ hR
  dsimp only
  rw [if_pos g', if_pos g']
  intro k hk i s t hs0 hst ht1 hd n' x x0 xn hx γ hγ G z
  have L4 := h.four
  have np := h.pos
  have L1 : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have J2 : 2 ≤ 2*L*n := by nlinarith
  have hsμ : |(Pm' D F {q with ε := ε} μ m).τ * (Pm' D F {q with ε := ε} μ m).μ| ≤ D.τ := by
    change |F.X.P₀.τ * μ| ≤ _
    rw [hτ, abs_mul, abs_of_pos hD.τpos]
    nlinarith [h.mu, hD.τpos]
  have ca := vary_carried (W ε (Pm' D F {q with ε := ε} μ m) hor L) (le2 h.four) k n' x hx i
  rw [x0, xn] at ca
  exact key ε (Pm' D F {q with ε := ε} μ m) hor L (2*L*n) hq.e.1 hq.e.2.2.1 hsμ (FH.W13.Repairs.sigma_ok (CY.exp_ok hF) _ μ m)
    (by change 0 ≤ F.X.P₀.τ; rw [hτ]; exact hD.τpos.le)
    (hs hq hq.right.e.2.2.2 μ m L L1 h.ini h.sub h.mu) h.even h.four J2 _ h.stage h.early Empty _ _ _ _
    (vary_probes _ _ hD k n' x hx i) Finset.univ _ k (t-s) hk
    (fun u hu => ⟨by linarith [hu.1],by linarith [hu.2]⟩) ca (by linarith)
    (by rw [Real.volume_Ioc]; congr 1; ring) γ hγ G z

#print axioms needH9
end FH.B86S
