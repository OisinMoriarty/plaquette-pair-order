/-
FH.W13L_Point. The scalar inputs of `W13L_Final` at the actual parameters: P = Pm' D F q μ m, c = cq cst F q, N = J(L),
time side J a multiple of 2L, β = D.τ J in one of the two ranges of H.13.
* `RQ.EarlierT`  as in `RQ.region`, from (LC2_j), j < N (`region_of_test` asks for the stronger LC);
* `Pre5` at N    from `NP.Part.Cover.prior`, with (LC_j), j < N, on the retained histories from `Paired`;
* `TopR` at N    from `TopBrL` (field `topL` of `RZ.Known`) and `Top10`; `StateRules` is not used: Theorem G.10 at L is a
                 premise of H.13 (`SupH`, by `TopWithLC`);
* `Deep`         from `deep_at`.
Order: b, cst, Clow, R₁, V₀, F; then t; then q, c, Cβ; then L1; then ε, L, μ, m, J, hor.
-/
import FH.W13L_Deep
import FH.RQ_Region
import FH.CY_HFeed
import FH.RZ_Close
set_option linter.unusedVariables false
noncomputable section
namespace FH.W13.L.Phys
open Classical FH.PA FH.R6 FH.HI FH.C FH.HX
open FH.PB hiding stB prefTB prefB
open FHGR.U (Adm3 LC2)
open FHG (Fix3 Par Thr InI Jd Rj)
open FH.RiskH.NP

/-- everything that `joint`, `locals`, `exact_b` ask from the point, except the probes and the operator identity -/
structure Point {D : Local} (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (A : ℝ) (R₁ V₀ : Cst → ℝ) (μ m : ℝ)
    (L J : ℕ) [NeZero L] [NeZero J] (hor : Bool) : Prop where
  cok : (cq cst F q).Ok
  rad : R₁ (cq cst F q) ≤ q.R₀
  eps : 0 < q.ε
  sig : 3 * (Pm' D F q μ m).σ ≤ 1
  tau : (Pm' D F q μ m).τ = D.τ
  mu : |(Pm' D F q μ m).μ| ≤ 1
  four : 4 ≤ L
  stage : 0 < Jd F q L
  inp : Inputs b q.ε hor (Pm' D F q μ m) L J (cq cst F q) A q.R₀ (Jd F q L)
  deep : Deep (cq cst F q) q.R₀ (V₀ (cq cst F q)) L J (Jd F q L)

set_option maxHeartbeats 2600000 in
theorem point [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr}
    (h1 : CstB6 CN.C40 D cst t1) (hLC : FH.CN.CstLC D cst t1) (h4 : SimplePath.TestBridge D b cst rk t4)
    (h5 : ∀ A > 0, ∃ t, FH.CY.GT.TopBrL D b cst rk A t) (Clow : ℝ) (hCl : 0 < Clow) (R₁ V₀ : Cst → ℝ)
    (F : Fix3) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ (q : Par) (c Cβ : ℝ), ∃ L1 : ℕ, ∀ ε, FHG.Par.Ok F t { q with ε := ε } →
      ∀ (L : ℕ) [NeZero L], Even L → L1 ≤ L → ∀ μ m, |μ| ≤ 1 → InI (FH.P.modelP D (prefB D b cst)) F q L μ →
        FHG.Sub (FH.P.modelP D (prefB D b cst)) ε μ m →
        FH.HY.LCat rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m Clow L →
        FHGR.U.Top10 rk (FH.P.modelP D (prefB D b cst)) F { q with ε := ε } μ m L →
        ∀ (J : ℕ) [NeZero J], 2 * L ∣ J → (BLow L (D.τ * J) ∨ BHigh c Cβ L (D.τ * J)) → ∀ hor,
          Point b cst F { q with ε := ε } (Clow+1) R₁ V₀ μ m L J hor := by
  obtain ⟨t5,h5⟩ := h5 Clow hCl
  obtain ⟨t2,h2⟩ := R6.inpC (b := b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨_,h3⟩ := FH.CT.cht hD b cst
  obtain ⟨t7,h7⟩ := SimplePath.of_test hD h1 h3 h4
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  refine ⟨((((t1 F).sup (t2 F)).sup (t7 F)).sup (t5 F)).sup
    ⟨0,fun a l r e => max (CY.minimum (Clow+1) (cst F a l r e)) (max 1 (R₁ (cst F a l r e))),1,zero_lt_one⟩, fun q c Cβ => ?_⟩
  by_cases hg : 1 ≤ q.R₀ ∧ 0 < (cq cst F q).cs
  swap
  · refine ⟨0, fun ε ok => absurd ?_ hg⟩
    obtain ⟨⟨⟨c1,-,-⟩,-⟩,-⟩ := h1 _ ok.left.left.left.left
    exact ⟨(le_max_left _ _).trans ((le_max_right _ _).trans ok.right.R.2), c1.s.1⟩
  obtain ⟨L1,HL⟩ := FH.HY.thrL (Adm3.ok hF) hg.1 hg.2 (A := 1) 1
  obtain ⟨L2,HD⟩ := deep_at (Adm3.ok hF) hg.1 (V₀ (cq cst F q)) ((2 + |Cβ|) / D.τ)
  refine ⟨max (max L1 L2) 4, fun ε ok L _ ev hL μ m hμ hi hs hlc htop J _ hJ hr hor => ?_⟩
  have l1 := ((le_max_left L1 L2).trans (le_max_left _ 4)).trans hL
  have l2 := ((le_max_right L1 L2).trans (le_max_left _ 4)).trans hL
  have L4 : 4 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨J1,h200,-⟩ := HL L l1
  have ok1 := ok.left.left.left.left
  obtain ⟨⟨⟨c1,c2,c3⟩,e1,e2,_⟩,_⟩ := h1 _ ok1
  have eR (i) : (cq cst F q).Rj q.R₀ i = Rj F q i := by have e1' : (cq cst F q).ϱ = F.rh := e1; unfold Cst.Rj FHG.Rj; rw [e1']
  have LJ : L ≤ J := (Nat.le_mul_of_pos_left L two_pos).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne J)) hJ)
  have eJ : Even J := by obtain ⟨k,rfl⟩ := hJ; exact ⟨L*k, by ring⟩
  have L1' : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have LJ' : (L:ℝ) ≤ J := by exact_mod_cast LJ
  have ρ1 : 1 ≤ F.rh := (Adm3.ok hF).s.2.1.le
  have size (i) (h : i < Jd F q L) : 200 * Rj F q i ≤ L := by
    refine le_trans ?_ h200
    unfold FHG.Rj
    have : F.rh ^ i ≤ F.rh ^ (Jd F q L - 1) := pow_le_pow_right₀ ρ1 (by omega)
    have r0 : 0 ≤ q.R₀ := by linarith [hg.1]
    nlinarith [mul_le_mul_of_nonneg_left this r0]
  have hx := (Adm3.ok hF).x
  have sg : 3 * F.X.P₀.σ ≤ 1 := by linarith [hx.g11.1,hx.g11.2.1,hx.g1,hx.g2,hx.g12.1,hx.g12.2.2,hx.g11.2.2.2.2.1]
  have z0 : Jd F q L - 1 < Jd F q L := by omega
  have c4 : 69984*(cq cst F q).Cv^2 ≤ (cq cst F q).C4 := by
    have c2' : (cq cst F q).Cv = Cv := c2
    have c3' : (cq cst F q).C4 = C4 := c3
    rw [c2',c3']; exact h4'
  have r := CY.prepare (A:=Clow+1) (c:=cq cst F q) (by positivity) c1 c4 ((le_max_left _ _).trans ok.right.R.2)
  obtain ⟨md,inp⟩ := h2 F hF hτ _ ok1 ok.left.left.left.right μ m L (Jd F q L - 1) 0 L1' hi hs le_rfl zero_le_one L J hor ev eJ
    (size _ z0) ((size _ z0).trans LJ')
  have lk := h7 Clow hCl F hF hτ _ ok.left.left.right (hLC F hF hτ _ ok1) μ m L (Jd F q L - 1) 0 L1' hi hs le_rfl zero_le_one
    L J hor ev eJ (size _ z0) ((size _ z0).trans LJ') (fun k h => hlc k (h.trans_lt z0))
  have per (j) (h : j < Jd F q L) : 200 * (cq cst F { q with ε := ε }).Rj q.R₀ j ≤ (pmC L J (Pm' D F { q with ε := ε } μ m) hor).per := by
    change _ ≤ min (L:ℝ) (J:ℝ)
    rw [show (cq cst F { q with ε := ε }).Rj q.R₀ j = Rj F q j from eR j]
    exact le_min (size j h) ((size j h).trans LJ')
  refine ⟨c1,(le_max_right _ _).trans ((le_max_right _ _).trans ok.right.R.2),ok.e.1,sg,hτ,hμ,L4,J1,⟨?_,?_,?_⟩,?_⟩
  · unfold RQ.EarlierT; intro F₀ T i hi'
    have hy : ‖(0 : C.Fld)‖ ≤ (CN.thin (cq cst F { q with ε := ε }) (Clow+1)).del q.R₀ (i+1) := by
      rw [← CN.cx_zero]; exact CN.cx_zero_le r.ctl.hc r.ctl.r1 _
    have v : FH.RiskH.NP.Cycle.Input (CY.model L J (Pm' D F { q with ε := ε } μ m) hor) (FH.RiskH.NP.General.chosen 0 L J) (FH.RiskH.NP.General.good 0) (mGB L J) KiB agB
        (Clow+1) (cq cst F { q with ε := ε }) q.R₀ (famC (F0B b ε (Pm' D F { q with ε := ε } μ m) hor L J (cq cst F { q with ε := ε }).κ 0)) i :=
      ⟨r,FH.RiskH.NP.General.cover _ _ _ _ _,FH.RiskH.NP.General.localK _ _ _ false,FH.RiskH.NP.Inset.localizer _ _ _ false,md,inp,
        fun X G h => R6.spn_bal hD b ε (Pm' D F { q with ε := ε } μ m) hor _ 0 X G h,per i hi',fun k h => lk k (Nat.le_sub_one_of_lt (lt_of_le_of_lt h hi'))⟩
    refine v.single hy ?_ (C86P.Physical.volume (Pm' D F { q with ε := ε } μ m) hor L J)
    rw [show (cq cst F { q with ε := ε }).Rj q.R₀ i = Rj F q i from eR i]
    linarith [size i hi', Nat.cast_nonneg (α:=ℝ) L,Nat.cast_nonneg (α:=ℝ) J]
  · exact (FH.RiskH.NP.General.cover 0 L J (Pm' D F { q with ε := ε } μ m) hor).prior (by positivity) r.pre md
      (FH.RiskH.NP.General.localK _ _ _ false) (spn_ok _ fun i => (inp.ok i).conn.1) inp (FH.CN.spn_lokS _ inp.flag) _
      (fun j h => per j h)
      (fun j h => lk j (Nat.le_sub_one_of_lt h))
  · exact h5 F hF hτ _ ok.left.right μ m L ev hi hs J1 h200 hlc htop J hJ hor
  · obtain ⟨d1,d2⟩ := HD L l2 J (side_le hD.τpos (by omega) hr)
    refine ⟨d1,?_⟩
    have e2' : (cq cst F q).ν = F.νt := e2
    change _ ≤ (cq cst F q).Rj q.R₀ (Jd F q L) ^ (cq cst F q).ν
    rw [eR,e2']; exact d2
#print axioms point
end FH.W13.L.Phys
