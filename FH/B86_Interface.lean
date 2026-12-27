/-
FH.B86_Interface. Export of the group: H.6 (H8) and H.9 = (H12) for the actual scalar construction.
  h6s        : `W13.Repairs.H6s` (moments, corrections, (H8)), every history, from `Earlier`
  needH9A    : `C86Q.Final.NeedH9` (couplings coupA)
  needH9U    : `C86Q.Final.NeedH9U hor`, the target of FH/C86Q_TAll.lean
  h9_forces  : `Interface.H9` for a set S not tied to δ forces every one-event entry to vanish;
               the repair is the premise `B86S.Carried` (see `B86T.h12T`)
-/
import FH.B86S_Need
import FH.C86Q_Final
import FH.B86T_Phys
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
noncomputable section
namespace FH.B86
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.C86Z FH.C86Z.Physical FH.C86Q

theorem h6s {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A B : ℝ) (hA : 0 ≤ A) : FH.W13.Repairs.H6s D c A B := by
  obtain ⟨R₁,h1,H⟩ := FH.B86T.Phys.h8 hD c hc A B hA
  refine ⟨R₁,h1,fun R₀ hR ε b P hor d J _ _ e0 hσ _ hd h4 T E _ _ r ρ τ hp N he => ?_⟩
  obtain ⟨h,H⟩ := H R₀ hR
  obtain ⟨m,k,-,v⟩ := H ε b P hor d J e0 hσ hd h4 N he T E r ρ τ hp
  exact ⟨m,⟨h,k⟩,v⟩

/-- the concrete couplings as a family without the side condition on d -/
def coupW {D : Local} (b : SBas D) : Wire.Coup D b := fun ε P hor d _ =>
  if h : 2 ≤ d then FH.W14.coupA b ε hor d h else
    ⟨fun _ _ => 0,fun _ _ => 0,fun a i => by simpa using onLink_nn i a,fun v => by simp; positivity⟩

theorem needH9A [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 : FHG.Fix3 → FHG.Thr}
    (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hor : Bool) : Final.NeedH9 rk b cst hor := by
  intro c₀ Cβ h0 hC A hA F hF hτ
  obtain ⟨Cs,e,t,p,l,H⟩ := FH.B86S.needH9 (rk := rk) (b := b) hD h1 hor (coupW b) c₀ Cβ h0 hC A hA F hF hτ
  refine ⟨Cs,e,t,p,l,fun q => ?_⟩
  obtain ⟨L1,H⟩ := H q
  refine ⟨L1,fun ε hq L _ hL μ m n _ h => ?_⟩
  have k := H ε hq L hL μ m n h
  have w : coupW b ε (Pm' D F {q with ε := ε} μ m) hor L = FH.W14.coupA b ε hor L (Wire.le2 h.four) := dif_pos (Wire.le2 h.four)
  rw [w] at k
  exact k

theorem needH9U (hor : Bool) : Final.NeedH9U hor := by
  refine ⟨R6.CN.C40,fun T D hD cst S _ _ => ?_⟩
  obtain ⟨t,h1,-⟩ := S.cb
  exact @needH9A (FH.R5.item3 T) D _ cst _ t hD h1 hor

/-- `Interface.H9` has no link between S and δ. If it is asked for every small δ at one S, all entries at one event vanish. -/
theorem h9_forces {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
    {c : Cst} (hc : c.Ok) {R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {N : ℕ} {Cs δ₀ : ℝ} (h0 : 0 ≤ Cs) (h1 : 0 ≤ δ₀)
    {S : Finset E} (h : ∀ δ > 0, Interface.H9 b ε P hor d J c R₀ r ρ τ N Cs δ₀ δ S) (ω G z) :
    Interface.oneEvent d ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on {z} ω G) S ≤ 0 := by
  have t := varpi_zero (Cs := Cs) (cs := 1/2) (R₀ := R₀) (δ₀ := δ₀) (by norm_num) hc.n.1 h1 h0
  exact ge_of_tendsto t (eventually_nhdsWithin_of_forall fun δ hδ => h δ hδ ω G z)

#print axioms h6s
#print axioms needH9A
#print axioms needH9U
#print axioms h9_forces
end FH.B86
