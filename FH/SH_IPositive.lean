/-
  The positive-price case recovers the parent net correction less twice the reduced price per net pin.
-/
import FH.SH_ITrials
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem High.price (h : High P s H) (hx : X.Ok) (hs : SameP X.X.P₀ P) (hd : 0 < s) :
    FH.F8.Price X (3/4*s) H H := by
  have hξ : 0 < P.ξ₁ := by rw [same_ξ hs]; exact (FHGR.exps hx).2.2.1
  have hu : 0 < 3/4*s := by positivity
  have hc : cstar P ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (P.K:ℝ)]) (by linarith)
  refine ⟨?_,?_,le_rfl⟩
  · have he := not_le.mp (h.test _ hu (by linarith))
    have ht := (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left
      (Real.rpow_nonneg hu.le P.ξ₁) hc)).trans he.le
    rw [same_ξ hs,same_cstar hs] at ht
    exact ht
  · exact (mul_le_mul_right' (ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))) _).trans_eq
      (one_mul _)

theorem positive (hx : X.Ok) (hp : FH.U.SPrior rk (XF X Cs ps) c)
    (h : FH.U.WitOk rk w c Cb) (hw : w.adm) (hf : c.H ≠ ⊤)
    (ha : er (4*q*c.a*c.D) ≤ c.Hact) (hr : c.Hact ≤ c.H)
    (hd : 1 < c.D) (hq : 0 < q*c.a*c.D)
    (hl : er (c.D^(c.P.γ/c.P.p₁)) ≤ er (q*c.a*c.D)) :
    Nonempty (Offer rk X c w (q*c.a*c.D) (2*q*c.a*c.D*|(w.m:ℝ)|)) := by
  let ρ := q*c.a*c.D
  have hs : SameP X.X.P₀ c.P := hp.same
  have hz := ne_top_of_le_ne_top hf hr
  have he : 4 * ρ ≤ c.Hact.toReal := (ENNReal.ofReal_le_iff_le_toReal hz).mp
    ((ENNReal.ofReal_le_ofReal (by unfold ρ; nlinarith)).trans ha)
  have hh := high hx hs hd hf (hl.trans ((ENNReal.ofReal_le_ofReal (by
    change ρ ≤ 4*q*c.a*c.D
    rw [show 4*q*c.a*c.D = 4*ρ by unfold ρ;ring]
    change 0 < ρ at hq;linarith)).trans (ha.trans hr)))
  have hm := high hx hs hd ENNReal.ofReal_ne_top hl
  have hk : 2 ≤ c.P.K := by rw [hs.2.2.2.2.2.2.2.2.2];exact (by norm_num : 2 ≤ 256).trans hx.x.kk.2.1
  have ht : 0 < c.r₀ := (Real.exp_pos _).trans_le hp.par.2.2.1
  apply Shift.done (d:=c.Hact.toReal - 2*ρ) _ h hq.le (hm.price hx hs (by linarith)) (low h)
  refine ⟨?_,?_,hh.votes hm hk ht h.flags rk⟩
  · intro fl hv
    rw [admitted hw,show 2*q*c.a*c.D = 2*ρ by unfold ρ;ring,←sub_mul]
    change 0 < ρ at hq
    exact mul_le_mul_of_nonneg_left (pins_bound h hw hv) (by linarith)
  · unfold Case.g gOf
    rw [if_neg hz,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hq.le,←Real.exp_add]
    exact le_of_eq (by unfold ρ;congr 1;ring)

#print axioms positive
end FH.QG.SH.Gauge
