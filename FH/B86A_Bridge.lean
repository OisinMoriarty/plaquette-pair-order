import FH.B86A_Prefix
import FH.B86T_Cell
open FH.C FH.R6 FH.PB
noncomputable section
namespace FH.B86A
set_option maxHeartbeats 1200000 in
theorem bridge (Cv : ℝ) (hv : 1 ≤ Cv) :
    ∃ K : ℝ, ∀ (c : Cst) (C₅ Cr B C : ℝ) (D : ℕ), c.Ok → c.Cv = Cv → K ≤ c.C4 →
    0 ≤ B → 0 ≤ C → ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
    ∃ h : ℕ → ℝ, h 0 = B ∧
    ∀ (P : PM) (mG : MeasurableSpace (ML P)) (Ki : P.Cb → P.Hist → ℕ)
      (g : ℝ) (agree) (F : Fam P g) (ok : Finset P.Cell → ML P → Prop) (i : ℕ),
      Mod6 P mG Ki ok g agree c C₅ R₀ → OkC ok →
      In5 mG agree c (c.lam R₀ 0) Cr F → (∀ a, FH.R6.CN.LokS ok (F.lab a)) →
      200 * c.Rj R₀ i ≤ P.per →
      (∀ k ≤ i, FH.R6.CN.LCrS P ok g (c.Rj R₀ k) (stage c R₀ F k).1 c.r₀ c.K c.Ccl c.ccl c.Clow) →
      Prefix c R₀ C D h F (i+1) ∧
      ∀ j ≤ i, FH.B86T.Book c R₀ j (lifted (h j) (stage c R₀ F j).2)
        (c.lam R₀ j - h j) c.ν := by
  obtain ⟨K,H⟩ := FH.R6.CN.pre6 Cv hv
  refine ⟨K, fun c C₅ Cr B C D hc he h4 hb hC => ?_⟩
  obtain ⟨a,ha,A⟩ := H c C₅ Cr hc he h4
  obtain ⟨b,hb',U⟩ := uniform c hc D B C hb hC
  obtain ⟨d,_,T⟩ := FH.R6.CN.thr c C₅ hc
  refine ⟨max a (max b d), le_max_of_le_left ha, fun R₀ hr => ?_⟩
  simp only [max_le_iff] at hr
  obtain ⟨h,h0,W⟩ := U R₀ hr.2.1
  refine ⟨h,h0,fun P mG Ki g agree F ok i hM hk hi hm hp hl => ?_⟩
  have pre := A R₀ hr.1 P mG Ki g agree F ok i hM hk hi hm hp hl
  have pr := W F (i+1) (fun j hj => (pre j hj).B) (fun j hj x =>
    ⟨((pre j hj.le).lab x).1.A0, ((pre j hj.le).lab x).2.1⟩)
  refine ⟨pr,fun j hj => ?_⟩
  have p := pre j (by omega)
  have th := (T R₀ hr.2.2).1
  have pk : 200 * c.Rj R₀ j ≤ P.per := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hp
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith [hc.r.1] : 1 ≤ c.ϱ) hj)
      (by linarith [th.h1])
  have st : FH.R6.CN.StartS mG ok agree c R₀ j (stage c R₀ F j).1 (stage c R₀ F j).2 :=
    ⟨pk,hl j hj,p.lab,p.okm,p.pot,p.c17,p.B⟩
  have geo := FH.B86T.geometry hM hc th hk st
  exact ⟨⟨geo.gx,geo.mass,geo.near,geo.diam⟩,
    fun x => mul_nonneg (p.lab x).1.A0 (Real.exp_pos _).le,
    pr.site j (by omega),pr.decay j,Rj1 hc th.h1 j,hc.v⟩
#print axioms bridge
end FH.B86A
