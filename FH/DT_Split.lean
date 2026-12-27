/-
Pass from the uncut torus list to its graph-kernel list, for any selected interior moves.
-/
import FH.DT_Kernel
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

theorem amp_prod_nn (P : Params) (L : List Ev) : 0 ≤ (L.map (ampL P 0 0)).prod := by
  induction L with
  | nil => simp
  | cons y l ih => exact mul_nonneg (ampL_nn le_rfl y) ih

theorem split_wL {ε : ℝ} (pf : FHGR.U.PotOkM ε Φ) (P : Params) (hl : Unrestr Q lam)
    (he : ∀ i, Interior Q (ts i) (ev i)) (L : List Ev)
    (h : Nice ⟨lam.wlo,chron (lam.timed ++ (lst ts ev ++ L).map FH.HX.Cu.tmE)⟩) :
    wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi lam.timed (lst ts ev ++ L) ≤
      er ((lst ts ev).map (ampL P 0 0)).prod *
      wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi (presG Q lam (inserted ts ev 0)) L := by
  obtain ⟨a,b,c⟩ := match_history h (pres_tv (Λ := 0) hl he L)
  have eq : FHG.PhiOnM Φ Q .open_ [] ⟨lam.wlo,chron (presG Q lam (inserted ts ev 0) ++ L.map FH.HX.Cu.tmE)⟩ =
      FHG.PhiOnM Φ Q .open_ [] ⟨lam.wlo,chron (lam.timed ++ (lst ts ev ++ L).map FH.HX.Cu.tmE)⟩ := by
    rw [FHG.PhiOnM]
    exact tsum_congr fun X => by rw [pf.reads _ _ _ [] [] (a X) rfl]
  have hn : 0 ≤ ((lst ts ev).map (ampL P 0 0)).prod :=
    amp_prod_nn _ _
  unfold wL
  dsimp only
  rw [b,eq]
  split_ifs with h1 h2
  · rw [List.map_append,List.prod_append,mul_assoc,ENNReal.ofReal_mul hn]
  · obtain ⟨u,v,r,rv⟩ := h1
    exact False.elim (h2 ⟨fun y hy => u y (List.mem_append_right _ hy),v,(c v).2 r,rv⟩)
  all_goals exact zero_le _

theorem amp_prod {P : Params} {L : List Ev} (h : ∀ y ∈ L, Mv m y.2) :
    (L.map (ampL P 0 0)).prod = (P.τ/2)^L.length := by
  induction L with
  | nil => simp
  | cons y l ih =>
    obtain ⟨x,o,a,b,a',b',r,_⟩ := h y (List.mem_cons_self ..)
    have e : ampL P 0 0 y = P.τ/2 := by simp [ampL,r,BR.mvE,amplitude]
    rw [List.map_cons,List.prod_cons,e,ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      List.length_cons,pow_succ']

def bd (P : Params) (m : ℕ) : ℝ := (2 * (FH.BR.bdC (FHG.tbox m m)).card + 64) * P.ε₀


theorem point {P : Params} (hm : 2 ≤ m) (pf : FHGR.U.PotOkM P.ε₀ Φ)
    {w : Word} {N : ℕ} {s : Fin N → ℝ} {f : Fin N → FreeEvent} (D : Dt m m w s f)
    {A L B : List Ev} (hA : A.Perm (L ++ lst ts ev))
    (ha : ∀ y ∈ A, Mv m y.2) (hp : (A ++ B).Perm (lst s f)) (hl : Unrestr (FHG.tbox m m) (recT m w L))
    (hL : ∀ y ∈ L, Wr m y.2) (hn : ∀ y ∈ lst ts ev ++ B, ¬ Wr m y.2)
    (he : ∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) :
    FHG.weightT P 0 (FHG.Fld.of 0) Φ (FH.P.TH m m w s f) ≤
      er (Real.exp (bd P m)) * er ((P.τ/2)^A.length) *
      wL P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m) w w
        (presG (FHG.tbox m m) (recT m w L) (inserted ts ev 0)) B := by
  have p := (hA.symm.append_right B).trans hp
  rw [List.append_assoc] at p
  have u := tor_pt (P := P) hm D p hL hn (le_refl (0:ℝ)) 0 pf
  have v := split_wL pf P hl he B (nice_bx hm D p hL hn)
  have z : (P.τ/2)^A.length =
      (L.map (ampL P 0 0)).prod * ((lst ts ev).map (ampL P 0 0)).prod := by
    rw [← List.prod_append,← List.map_append]
    exact ((hA.map _).prod_eq.symm.trans (amp_prod ha)).symm
  refine u.trans ((mul_le_mul_of_nonneg_left v (zero_le _)).trans (le_of_eq ?_))
  rw [z,ENNReal.ofReal_mul (amp_prod_nn _ _)]
  simp only [bd,recT,mul_assoc]
end Charge
end FH.DT
#print axioms FH.DT.Charge.point
