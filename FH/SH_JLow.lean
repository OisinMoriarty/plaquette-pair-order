/-
  The zero-pin minimum-cell estimate using the full Poisson sum, so that no geometry of the field faces is needed inside the cell.
-/
import FH.SH_JBoard
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

open FH.BR
variable {τ : Case} {Cs : ℝ}

theorem limit (potOk : FH.U.PotOkM τ.P.ε₀ τ.Φ) (eps : 0 ≤ τ.P.ε₀)
    (ht : Test F) (hc : 0 ≤ Cs) (hm : |τ.P.μ| ≤ Cs) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) (ℓ : List Ev) :
    energy τ E Q lam Graph.empty [] F ℓ ≤ (2 * τ.P.τ * Cs + 3 + 4) * Q.vol := by
  have tq := τ.P.hτ
  have v := volume_nn Q
  have he := net_nonpos (Q:=Q) (r:=F.edge) (fun e => Fin.elim0 e)
  have ho := BR.occ_bounds Q lam.wlo (events lam Q Graph.empty ℓ)
  have h1 := mul_le_mul hm ho (abs_nonneg _) hc
  have h2 := mul_le_mul_of_nonneg_left h1 tq.le
  rw [← abs_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (le_abs_self (τ.P.μ * occupation Q lam.wlo
    (events lam Q Graph.empty ℓ))) tq.le
  have h4 : pot τ.Φ E Q lam Graph.empty ℓ ≤ 3*Q.vol := (le_abs_self _).trans
    ((FH.U.phi_boundF potOk eps hl E Graph.empty.marks _).trans
      (mul_le_of_le_one_left (by positivity) potOk.small))
  have h5 := ht.cost Q lam.wlo (events lam Q Graph.empty ℓ)
  unfold energy
  rw [show MF.premium [] = 0 by rfl]
  linarith only [he,h2,h3,h4,h5]

theorem limit_pt (potOk : FH.U.PotOkM τ.P.ε₀ τ.Φ) (eps : 0 ≤ τ.P.ε₀)
    (ht : Test F) (hc : 0 ≤ Cs) (hm : |τ.P.μ| ≤ Cs) (hl : 1 ≤ Q.len)
    (E : ExtM) (lam : Record) {ℓ : List Ev} :
    cash rk τ E Q lam Graph.empty [] F ℓ ≤ er (Real.exp ((2 * τ.P.τ * Cs + 3 + 4) * Q.vol)) *
      (ℓ.map fun y => eventCap τ.P Q y.2).prod := by
  classical
  rw [cash]
  split_ifs with hh
  swap
  · exact zero_le _
  have hr : ∀ y ∈ ℓ, er (rate τ F y) ≤ eventCap τ.P Q y.2 := by
    intro y hy
    rw [eventCap,if_pos (BR.ok_mem (hh.1 y hy))]
    exact ENNReal.ofReal_le_ofReal (cap τ (ht.jumps y Q (hh.1 y hy)))
  have hpow := ENNReal.ofReal_le_one.mpr (pow_le_one₀ (g_nonneg τ) (g_le τ) (n:=nSrc Q Graph.empty))
  have he := ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (limit potOk eps ht hc hm hl E lam ℓ))
  rw [show odds rk τ.P τ.H [] Q lam Graph.empty ℓ = 1 by rfl,mul_one,mul_comm _ (er (Real.exp (energy ..)))]
  exact mul_le_mul' he ((mul_le_of_le_one_left' hpow).trans (crossing ℓ hr))


def bottom (P₀ : Params) (c : DConst) : ℝ :=
  2 * P₀.τ * |c.cμ| + 3 + 4 + 4224 * P₀.τ + |c.Mp|

theorem bottom_nn (P₀ : Params) (c : DConst) : 0 ≤ bottom P₀ c := by
  have := P₀.hτ
  unfold bottom; positivity

theorem Env.minimum (h : Env P₀ c S Φ D Cp rk) (htF : Test F) (hl : 1 ≤ Q.len) :
    Budget rk (trial S Φ D) F Q ((S.P.p + bottom P₀ c)*Q.vol) := by
  intro lam _
  have mu := h.ok.mu.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) h.ok.eps).trans
    (mul_le_of_le_one_right (abs_nonneg _) h.pot.small))
  have hl' : Q.t0 < Q.t1 := by unfold Box.t1;linarith
  have ht := S.P.hτ
  let A := er (Real.exp ((2 * S.P.τ * |c.cμ| + 3 + 4) * Q.vol))
  have hh := HX.Cu.exp_sum (eventCap S.P Q) hl' (by positivity) (event_sum S.P Q) A
  rw [MF.mass_eq]
  refine le_trans ?_ (hh.trans ?_)
  · refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e =>
      setLIntegral_mono' (FH.HX.Sh.Sx_meas Q.t0 Q.t1 n) fun ts _ => ?_
    have hm := limit_pt (rk:=rk) (Q:=Q) (τ:=trial S Φ D) (ℓ:=lst ts e)
      h.pot h.ok.eps htF (abs_nonneg _) mu hl .open_ lam
    rw [List.map_ofFn,List.prod_ofFn] at hm
    exact hm
  · unfold A
    rw [er_exp,FH.F4.card_sites,show Q.t1-Q.t0 = Q.len by unfold Box.t1; ring,h.ok.same.τ]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hp : 0 ≤ S.P.p + |c.Mp| := by
      linarith [h.ok.pr,neg_le_abs S.P.p,le_abs_self c.Mp]
    unfold bottom Box.vol
    have hv' := mul_nonneg hp (volume_nn Q)
    unfold Box.vol at hv'
    linarith only [hv']


#print axioms Env.minimum
end FH.QG.SH.Avg
