/-
Small sides. The filled kernel with arbitrary extra prescribed ordinary jumps is controlled by F8_K, using the pressure tie.
-/
import FH.DT_Large
import FH.F4_Bare
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

theorem pres_in (hl : Unrestr Q lam) (he : ∀ i, Interior Q (ts i) (ev i)) :
    ∀ q ∈ presG Q lam (inserted ts ev Λ), (∀ u ∈ q.us, u.x ∈ Q.sites) ∧ Q.t0 ≤ q.t ∧ q.t ≤ Q.t1 := by
  rw [presG_eq hl he]
  intro q hq
  rcases List.mem_append.1 hq with hq|hq
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.1 hq
    obtain ⟨_,x,t,s,_⟩ := hl a ha
    exact ⟨fun _ h => (List.mem_singleton.1 h).symm ▸ x,t.le,s.le⟩
  · obtain ⟨v,_,rfl⟩ := List.mem_map.1 hq
    have hn := node_inside (Λ := Λ) he v
    change (node ts ev (Fin.castAdd (n*2) v)).In _ at hn
    simp only [node,Fin.append_left,unitV,nd,Node.In,Node.site,Node.time] at hn
    obtain ⟨x,t,s⟩ := hn
    exact ⟨fun _ h => (List.mem_singleton.1 h).symm ▸ x,t.le,s.le⟩

theorem small (P₀ : Params) {c : DConst} {cp : ℝ} (hcp : 0 ≤ cp) (hμ : 0 ≤ c.cμ) :
    ∃ U : ℝ, 0 < U ∧ ∀ {S : State} {m : ℕ} {Φ : MPot} {lam : Record} {n : ℕ}
      {ts : Fin n → ℝ} {ev : Fin n → FreeEvent},
      SOk P₀ c S → F4.PTie S.P cp → 0 < m → S.P.ε₀ * m ≤ 1 →
      FHGR.U.PotOkM S.P.ε₀ Φ → Unrestr (FHG.tbox m m) lam →
      (∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) →
      Kins S.P m Φ lam ts ev 0 ≤ er (Real.exp (S.P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+S.P.σ))) := by
  obtain ⟨Cb,_,h⟩ := F4.F8_K P₀.hτ
  obtain ⟨C0,hC,H⟩ := h c.cμ cp hμ hcp
  refine ⟨1+3*C0,by positivity,?_⟩
  intro S m Φ lam n ts ev hs tie hm hx pf hl he
  have ok : F4.POk S.P P₀.τ c.cμ cp := ⟨hs.same.τ,hs.eps,hs.mu,hs.nu,tie⟩
  have pp := H S.P ok 0 le_rfl 0 (FHG.tbox m m) (by rw [n3z]; norm_num)
    (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) _ _ (pres_in (Λ := 0) hl he) (open_bound hm pf)
  refine (pp.1 lam.wlo lam.whi).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
  have y : (1:ℝ) ≤ m := by exact_mod_cast hm
  have s := hs.exp.σpos
  have w : (m:ℝ)^2 ≤ (m:ℝ)^(2+S.P.σ) := by
    rw [← Real.rpow_natCast (m:ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le y (by push_cast; linarith)
  have v := mul_le_mul_of_nonneg_right hx (sq_nonneg (m:ℝ))
  have u := mul_le_mul_of_nonneg_left v hC.le
  have z := mul_le_mul_of_nonneg_left w hC.le
  rw [F4.bE,n3z,tb_vol hm,show (FHG.tbox m m).len = m by simp [FHG.tbox,hm]]
  dsimp only [FHG.tbox]
  linarith
end Charge
end FH.DT
#print axioms FH.DT.Charge.small
