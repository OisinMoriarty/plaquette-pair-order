/-
Concrete World for Rules10. The active graph predicate can be supplied
separately from all parameter choices and all analytic estimates.
-/
import FH.P84R_Size
import FH.HX_WR
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model topR Jd Rj prm Pref InI Sub)
variable {F : Fix3} {q : Par} {b L J : ℕ} {M : Model}
    {μ m : ℝ} {t : Thr} {valid : Network L J → Prop}

def rank : RankRule := W.rkF (K.rkK b₀)

def concrete (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (b L J : ℕ)
    (valid : Network L J → Prop) : World :=
  ⟨prm M F q μ m,rank,Pref M F q μ L,L,J,q.Λ,q.r₀,topR F q L,
    radius b L F.X.P₀.K,3/2*q.Df,valid⟩

def initThreshold (F : Fix3) : Thr :=
  ⟨max 1024 F.X.P₀.B,fun _ _ _ _ => 1,1,one_pos⟩

theorem reserve (h : q.Ok F t) : q.Df ≤ q.r₀ := by
  have d := h.Df.2
  have a : q.Df ≤ q.Λ :=
    le_trans (by simpa using pow_le_pow_right₀ d (by decide : 1 ≤ 4)) h.Λ
  exact le_trans (by nlinarith : q.Df ≤ 2*q.Λ^2+1)
    ((Real.add_one_le_exp _).trans h.r)

theorem Room.scale (h : Room F q b L) (hF : F.Ok)
    (o : q.Ok F (initThreshold F))
    (φ : FHGR.U.PotOkM q.ε₀ (Pref M F q μ L))
    (m : ℝ) (J : ℕ) (valid : Network L J → Prop) :
    Scales (concrete M F q μ m b L J valid) := by
  let k : ℝ := F.X.P₀.K
  have k₂ : 2 ≤ k := by
    have : 256 ≤ k := by unfold k;exact_mod_cast hF.x.kk.2.1
    linarith
  have dk := max_le_iff.mp (show max 1024 (F.X.P₀.B:ℝ) ≤ q.Df from o.Df.1)
  have r := reserve o
  have g : k*Real.sqrt L ≤ radius b L F.X.P₀.K :=
    le_trans (mul_le_mul_of_nonneg_right (by nlinarith : k ≤ k^2)
      (Real.sqrt_nonneg _)) h.deep
  have s : Real.sqrt L ≤ k*Real.sqrt L :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith)
  refine ⟨φ.meas,K.rkK_M b₀,k₂,?_,?_,dk.2.trans r,?_,?_,?_,?_⟩
  · change 1024 ≤ 3/2*q.Df
    linarith [dk.1]
  · change (F.X.P₀.B:ℝ) ≤ 3/2*q.Df
    linarith [dk.1,dk.2]
  · change 3/2*q.Df ≤ k*q.r₀
    nlinarith [dk.1]
  · exact (mul_le_mul_of_nonneg_left h.small_top (by linarith : 0 ≤ k)).trans g
  · exact (max_le_iff.mp h.room).1.trans (s.trans g)
  intro x l u
  exact tiny_price (o.Df.2.trans (r.trans l)) (u.trans h.small_top)

theorem finite_model [FHGR.U.Item3] {D : HI.Local} (hD : D.Good) (pref) :
    ∃ t : Thr, ∀ (F : Fix3), FHGR.U.Adm3 F → ∀ q : Par, q.Ok F t →
    ∀ μ m (b L J : ℕ), 2 ≤ L → 0 < J → InI (P.modelP D pref) F q L μ →
    Sub (P.modelP D pref) q.ε μ m →
    FHGR.U.PotOkM q.ε₀ (Pref (P.modelP D pref) F q μ L) →
    ∀ valid, (concrete (P.modelP D pref) F q μ m b L J valid).finite := by
  obtain ⟨t,ht⟩ := HX.Ex.prm_bd hD pref
  refine ⟨t,fun F hf q hq μ m b L J hl hj i s φ v => ?_⟩
  obtain ⟨_,o,w,r⟩ := ht F hf q hq L μ m (by exact_mod_cast (by omega : 1 ≤ L)) i s
  refine ⟨by change 0 < L;omega,hj,?_,r,?_,⟨_,φ.small,φ.norm,φ.meas⟩,le_rfl,zero_le_one⟩
  · change |μ| ≤ 2
    linarith
  norm_num [FHG.Fld.nm,FHG.Fld.zero]

#print axioms reserve
#print axioms Room.scale
#print axioms finite_model
end FH.P84R
