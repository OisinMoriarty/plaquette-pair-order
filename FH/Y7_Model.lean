/-
FH.Y7_Model. The field part of G.7 for modelP at the actual pin rate.
-/
import FH.Y7_Late
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Y7
open FH.C FH.R6 Classical
local notation "er" => ENNReal.ofReal
open FH FH.HX.Cu FH.BR FH.C13 FHG FHGR.U FHGR.U.W FHGR.U.X
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {D C μ m g s₀ C₁₇ CK Cl Cy u a b ε : ℝ} {j J i d : ℕ} {y : FHG.Fld}
    {Φ Ψ Υ : FHG.MPot} {Q : Box}

open FH.P FH.HI FH.PA
variable {D₁ : Local}

/-- Independence at the sole point where the skew coordinate has multiple
encodings. It suffices to compare with the chosen zero representative. -/
def Axis (D : Local) (b : SBas D) (cst : CstF) :=
  ∀ (F : Fix3), F.X.P₀.τ = D.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t →
    ∀ μ : ℝ, |μ| ≤ 1 → ∀ m k g y y', FH.W.cx y = 0 → FH.W.cx y' = 0 →
      prefB D b cst F q μ m k y g = prefB D b cst F q μ m k y' g

theorem zero_data [Item3] (h : FHGR.U.X.Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u) :
    FHGR.U.X.Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g FHG.Fld.zero j u := by
  refine { h with
    h_y := ?_
    h_c17 := fun i hi p => ⟨(h.h_c17 i hi p).2,(h.h_c17 i hi p).2⟩ }
  have : FHG.Fld.zero.nm = 0 := by simp [FHG.Fld.nm,FHG.Fld.zero]
  rw [this];exact (show 0 ≤ y.nm from Real.sqrt_nonneg _).trans h.h_y

theorem cx_nil : FH.W.cx FHG.Fld.zero = 0 := cx_align FHG.Fld.zero

set_option maxHeartbeats 1700000 in
theorem field [Item3] (hD : D₁.Good) (b : SBas D₁) (cst : CstF)
    (orient : Axis D₁ b cst)
    (c : C10yS rk (modelP D₁ (prefB D₁ b cst)))
    (f : Increment rk (modelP D₁ (prefB D₁ b cst))) :
    Gc7.Field rk (modelP D₁ (prefB D₁ b cst)) := by
  let M := modelP D₁ (prefB D₁ b cst)
  intro F hF ht s₀ C₁₇ Cl CK h
  obtain ⟨tw,w⟩ := HX.Ex.prm_bd hD (prefB D₁ b cst)
  obtain ⟨tn,n⟩ := Sc7.norm_of_stages hF ht c Cl C₁₇
  obtain ⟨ta,k⟩ := orient F ht
  obtain ⟨te,e⟩ := early f hF ht Cl
  obtain ⟨U,a⟩ := eventually_atTop.mp (((late hF C₁₇).and (above hF.ok)).and (eventually_ge_atTop 256))
  let tr : FHG.Thr := ⟨U,fun _ _ _ _ => 0,1,one_pos⟩
  refine ⟨((tw.sup tn).sup (ta.sup te)).sup tr,?_⟩
  intro Cy hc
  obtain ⟨dn,kn⟩ := n Cy hc
  obtain ⟨de,ke⟩ := e Cy hc
  obtain ⟨dp,kp⟩ := eventually_atTop.mp (price hF.ok hc h)
  refine ⟨max (max dn de) (max dp 1),?_⟩
  intro q hq μ m d g y j u hd dat hu l Q sq side ext mk x
  simp only [max_le_iff] at hd
  have df : U ≤ q.Df := hq.right.Df.1
  have du : 1 ≤ q.Df := hq.Df.2
  have ue := a u (by linarith)
  have u256 : 256 ≤ u := ue.2
  have u1 : 1 ≤ u := by linarith
  have hr : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have D1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd.2.2
  obtain ⟨h0,_,hm,_⟩ := w F hF q hq.left.left.left d μ m D1 dat.h_i dat.h_sub
  have ee := hq.e0.2.2
  have p : |μ| ≤ 1 := by
    have k : 256 ≤ q.Df := (a _ df).2
    nlinarith
  have g0 : 0 < g := (Real.exp_pos _).trans_le dat.h_g11.1
  have g1 := (rate_bound g0 (zero_le_one.trans u1) l).2
  have z : ∀ y X x mk, M.pref F q μ 0 y g X x mk = 0 := fun y X x mk => prefB_zero _ _ X x mk
  have n1 := kn q hq.left.left.right s₀ CK μ m d g y j u hd.1.1 dat (z _)
  have n2 := kn q hq.left.left.right s₀ CK μ m d g FHG.Fld.zero j u hd.1.1 (zero_data dat) (z _)
  refine to_area ?_ n1 n2 (fun x m => prefB_empty x m) (fun x m => prefB_empty x m)
    sq side u256 ext mk x
  have b₁ := ue.1.1 q M μ g y j hr (fun i hi r => (dat.h_c17 i hi r).1)
  have b₂ := ue.1.1 q M μ g FHG.Fld.zero j hr (fun i hi r => (dat.h_c17 i hi r).2)
  have mid := ke q hq.left.right.right s₀ C₁₇ CK μ m d g y j u hd.1.2 dat g1 z
  dsimp only at mid
  have same : M.pref F q μ (min j (stop F q u)) (align y) g =
      M.pref F q μ (min j (stop F q u)) FHG.Fld.zero g := by
    unfold M
    rw [modelP_pref dat.h_sub,modelP_pref dat.h_sub]
    exact k q hq.left.right.left μ p m _ g _ _ (cx_align y) cx_nil
  rw [same] at mid
  refine ((b₁.trans mid).trans b₂.symm).mono ?_
  linarith only [kp d hd.2.1 g y u dat.h_g11 dat.h_y u1 ue.1.2 l]

#print axioms field
end FH.Y7
