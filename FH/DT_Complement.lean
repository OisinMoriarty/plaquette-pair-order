/-
Integrate out all unselected events after exposing a fixed list of moves, at zero tilt.
-/
import FH.DT_Pick
import FH.R8_Tor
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

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def rate (P : Params) (m : ℕ) : ℝ := P.τ/2 * Real.exp (load m)
theorem rate_pos (P : Params) (m : ℕ) : 0 < rate P m := by
  have := P.hτ; unfold rate; positivity
def base (P : Params) (m : ℕ) (U : ℝ) : ℝ := P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ) + bd P m

theorem combine (P : Params) (U : ℝ) {k : ℕ} (h : k ≤ n) :
    er (Real.exp (bd P m)) * er ((P.τ/2)^n) *
      er (Real.exp (P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ) + load m * k)) ≤
    er (Real.exp (base P m U)) * er ((rate P m)^n) := by
  have := P.hτ
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold rate base
  rw [mul_pow,← Real.exp_nat_mul]
  have u := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ n by exact_mod_cast h) (load_nn m)
  calc _ = (P.τ/2)^n * Real.exp
          (bd P m + (P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ) + load m * k)) := by
            rw [Real.exp_add (bd P m)]; ring
       _ ≤ (P.τ/2)^n * Real.exp
          ((P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ) + bd P m) + n * load m) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by positivity)
       _ = _ := by rw [Real.exp_add _ ((n:ℝ)*load m)]; ring

def OpenW (P : Params) (m : ℕ) (Φ : MPot) (w : Word) (pres : List Timed) :=
  Wk P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m) w w pres

theorem openW_J (P : Params) (hm : 0 < m) (Φ : MPot) (w : Word) (pres : List Timed) :
    J 0 m (FH.HX.Sh.up (OpenW P m Φ w pres)) =
    kernel P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m) w w pres := by
  have sx : ∀ n, simplex (FHG.tbox m m) n = Sx 0 m n := fun n => by
    unfold simplex Sx
    rw [show (FHG.tbox m m).t1 = m by simp [FHG.tbox,Box.t1,hm]]
    rfl
  rw [J_up,kernel]
  simp only [sx]
  rfl


set_option maxHeartbeats 850000 in
theorem complement {U : ℝ} (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (pf : FHGR.U.PotOkM S.P.ε₀ (Φp S m)) (kb : KBound S.P m (Φp S m) U)
    (w : Word) (hc : covers m I) (hs : ts ∈ Sx 0 m n) (hp : ∀ i, sel m I (ts i) (ev i)) :
    J 0 m (fun M => HX.Sh.ind (∀ y ∈ M, ¬ sel m I y.1 y.2) *
      FH.HX.Sh.up (W Φp S m w) (ms ts ev + M)) ≤
      er (Real.exp (base S.P m U)) * er ((rate S.P m)^n) := by
  have p : ∀ i, Mv m (ev i) := fun i => sel_mv (hp i)
  obtain ⟨L,k,s,f,e,hl,hL,hn,u,v,le⟩ := pick hm (wp m w) hs p
  let pres := presG (FHG.tbox m m) (recT m (wp m w) L) (inserted s f 0)
  let R := OpenW S.P m (Φp S m) (wp m w) pres
  have mk : MM (FH.HX.Sh.up R) := up_meas _ fun k g =>
    FH.P.weight_meas pf.toPotOkM S.P 0 0 (FHG.tbox m m) .open_ _ _ _ g
  refine le_trans (b := J 0 m fun M => er (Real.exp (bd S.P m)) * er ((S.P.τ/2)^n) * FH.HX.Sh.up R M) ?_ ?_
  · refine J_le (Set.finite_range ts).countable fun N t g ht hS => ?_
    by_cases c3 : ∀ y ∈ ms t g, ¬ sel m I y.1 y.2
    swap
    · rw [ind_f c3,zero_mul]; exact zero_le _
    rw [ind_t c3,one_mul]
    obtain ⟨N',t',g',ht',eM,r⟩ := merge_srt (f := ev) (ev := g) hs ht hS
    rw [← eM,up_eq _ _ ht'.1,up_eq _ _ ht.1]
    by_cases h0 : W Φp S m w N' t' g' = 0
    · rw [h0]; exact zero_le _
    obtain ⟨mv,D⟩ := W_good hd (by omega) ht' h0
    have mv' : ∀ y ∈ lst t' g', Mv m y.2 := lst_forall.2 mv
    have hN : ∀ y ∈ lst s f ++ lst t g, ¬ Wr m y.2 := by
      intro y hy
      rcases List.mem_append.1 hy with hy|hy
      · exact hn y hy
      have a : ∀ y ∈ lst t g, 0 < y.1 ∧ y.1 < m := lst_forall.2 ht.2
      have hmv := mv' y (r.mem_iff.1 (List.mem_append_right _ hy))
      rw [ms_list] at c3
      exact fun hwr => c3 y (Multiset.mem_coe.2 hy) (sel_wr hc (a _ hy).1 (a _ hy).2 hmv hwr)
    have i : ∀ y ∈ lst ts ev, Mv m y.2 := lst_forall.2 p
    have q := point (P := S.P) hm pf D e i r hl hL hN v
    rw [lst,List.length_ofFn] at q
    rw [W,R8.tor_wT _ _ _ _ hd hm _ ht'.1]
    refine q.trans (le_of_eq ?_)
    congr 1
    exact (weight_wL ..).symm
  · rw [J_mul mk]
    unfold R
    rw [openW_J _ (by omega)]
    exact (mul_le_mul_of_nonneg_left (kb hl u v) (zero_le _)).trans (combine _ _ le)

end Charge
end FH.DT
#print axioms FH.DT.Charge.complement
