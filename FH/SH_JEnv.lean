/-
  A zero-pin open law as an empty marked graph with no flags, at every disjoint field.
-/
import FH.SH_JBound
import FH.SH_YMoments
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

def trial (S : State) (Φ : MPot) (D : ℝ) : Case := ⟨S.P,1,0,256,⊤,⊤,Φ,D⟩

structure Env (P₀ : Params) (c : DConst) (S : State) (Φ : MPot) (D Cp : ℝ)
    (rk : RankRule) : Prop where
  ok : StateOk P₀ c S
  rep : FH.KQ.Sup S Φ
  press : J13.Press S D Cp
  nn : 0 ≤ Cp
  meas : FH.U.MeasOk rk

def Budget (rk : RankRule) (τ : Case) (F : Tilt Graph.empty) (Q : Box) (x : ℝ) : Prop :=
  ∀ lam, Unrestr Q lam → mass Q (cash rk τ .open_ Q lam Graph.empty [] F) ≤ er (Real.exp x)

theorem Budget.mono {τ : Case} (h : Budget rk τ F Q A) (e : A ≤ J) : Budget rk τ F Q J :=
  fun lam hw => (h lam hw).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr e))

theorem Env.pot (h : Env P₀ c S Φ D Cp rk) : FH.U.PotOkM S.P.ε₀ Φ :=
  ⟨(FH.T.potOk_iff (Φ:=Φ)).1 h.rep.2.toPotOkM,h.rep.2.empty,h.rep.2.conn⟩

theorem Env.charge (h : Env P₀ c S Φ D Cp rk) : toll S.P = toll P₀ := by
  unfold toll packC
  rw [h.ok.same.τ,h.ok.same.K]

theorem trial_free (hs : FH.KQ.Sup S Φ) (D : ℝ) (rk : RankRule) (b : V3_D)
    (Q : Box) {lam : Record} (hp : plain lam) (f : FreeList → ℝ≥0∞) :
    Zw rk S.P (trial S Φ D).g b Φ .open_ Q lam Graph.empty ⊤ [] f =
    weigh Q (density S b Q lam) f := by
  classical
  have hG : (trial S Φ D).g = 0 := by simp [Case.g,trial,gOf]
  have hn : nSrc Q Graph.empty = 0 := by simp [nSrc,Graph.empty]
  have he : edgeX Q 1 Graph.empty (fun _ => b) = 0 :=
    Finset.sum_eq_zero fun e _ => Fin.elim0 e
  have hm : Graph.empty.marks = [] := rfl
  have hx : (∑ e, if Full Q Graph.empty e then (Graph.empty.edge e).charge else 0) = 0 :=
    Finset.sum_eq_zero fun e _ => Fin.elim0 e
  simp only [Zw,hx,List.map_nil,List.sum_nil,neg_zero,add_zero,Real.exp_zero,ENNReal.ofReal_one,
    one_mul,ZG,hn,pow_zero,he,hm,hG,List.prod_nil]
  rw [no_caps hp,show nodes Q Graph.empty = [] by rfl,List.append_nil]
  have he' : PhiOnM Φ Q .open_ [] = PhiOn S.Φ Q .open_ := by rw [hs.1];rfl
  rw [he']
  rfl

#print axioms trial_free


end FH.QG.SH.Avg
