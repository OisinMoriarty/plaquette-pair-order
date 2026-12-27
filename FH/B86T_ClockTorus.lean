/-
FH.B86T_ClockTorus. **(H12) for the actual torus potential, at every retained history**, from `RQ.EarlierT`.
The constants precede R₀ and ε; no hypothesis on the clock remains.
-/
import FH.B86S_Start
import FH.B86T_ClockAll
import FH.RQ_Torus
import FH.D84C_Sparse
open MeasureTheory Filter
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C FH.W13 FH.RiskH FH.R5
open FH.C86Z FH.C86Z.Physical FH.RiskH.NP.Part FH.B86D FH.B86S
open FH.W13.Phys (stage_thin move_thin B0 cW)
open RQ (resW resF resL resS Pack)
local notation "er" => ENNReal.ofReal

section keep
variable {M : PM} {α : Type} {S : Set M.Hist} {ok : Finset M.Cell → ML M → Prop} {W : InnerJ α M} {A : Finset α}

/-- the clock of the kernel on the retained histories -/
theorem ker_keep (hS : MeasurableSet S) {δ : ℝ≥0∞} {CK r : ℝ} (h : KerClock ok W A δ CK r) :
    KerClock (M := keep M S) ok (resW S W) A δ CK r := by
  intro a Q t e ha hp hr G hG hi
  obtain ⟨ω,G',he⟩ := hr
  refine le_trans ?_ (h a Q ⟨t.s1,t.s2,t.sub,t.deep⟩ e ha hp ⟨ω.1,G',he⟩ G hG hi)
  change ∫⁻ ω : S, leg A (W.wi Q ω.1) ∂(M.ker 0 Q G e).comap Subtype.val ≤ _
  rw [lintegral_subtype_comap hS (fun ω => leg A (W.wi Q ω))]
  exact lintegral_mono' Measure.restrict_le_self le_rfl

/-- (H12) for a general model with a retained set, brought back to the original recursion -/
theorem carry [Fintype α] {E : M.Ext → Prop} (cov : Cover M 0 S E) {F : Fam M 0} {H : FamJ α F} {c : Cst} {a₀ C C₅ R₀ CK Λ : ℝ} {h : ℕ → ℝ} {N : ℕ}
    {mG : MeasurableSpace (ML M)} {Ki : M.Cb → S → ℕ} {agree : Finset M.Cell → S → S → Prop} {B : F.ι → ℝ} {δ : ℝ≥0∞}
    (S' : Scalars (M := keep M S) mG Ki ok agree (R6.CN.thin c a₀) C₅ R₀ 67 h (fam S F) N) (hC : 1 ≤ C)
    (rG : FH.W13.absorb (R6.CN.thin c a₀) (FH.W13.growth (C+8*c.Cv)) ≤ R₀) (w0 : W.Proj 0) (wr : InReg (M := keep M S) agree (resW S W))
    (hw : ∀ j < N, Weights (M := keep M S) C (Cst.Rj (R6.CN.thin c a₀) R₀ j) Ki ok (resW S W))
    (st : Start (M := keep M S) mG ok agree (R6.CN.thin c a₀).κ (h 0) (resF S H)) (hCK : 0 ≤ CK)
    (kc : ∀ j < N, KerClock (M := keep M S) ok (resW S W) A δ CK (Cst.Rj (R6.CN.thin c a₀) R₀ j))
    (h4 : 69984 * c.Cv^2 ≤ c.C4) (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) (h6 : 5 ≤ R₀)
    (k0 : Clk (M := keep M S) A δ (R6.CN.thin c a₀) R₀ 0 (stageJ (resW S W) (R6.CN.thin c a₀) R₀ (resF S H) 0).pot
      (stageJ (resW S W) (R6.CN.thin c a₀) R₀ (resF S H) 0).fam B Λ) (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hδ : δ = er t)
    (hL : Large (jetC c.Cv 0) (67+9+(0:ℕ)) c.ν R₀) (hL' : Large (budget c.ϱ * (729*c.Cv)) 3 3 R₀) :
    ∀ ω ∈ S, ∀ G z, leg A ((stageJ W c R₀ H N).pot.on {z} ω G) ≤
      er (FH.HR.varpi (clockC c.ϱ (expB (R6.CN.thin c a₀) CK Λ)) (1/2) c.ν (FH.HR.dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0) R₀ t) := by
  have w0' : (resW S W).Proj 0 := fun Q ω => w0 Q ω.1
  have hm := fun (j : ℕ) (hj : j < N) => (inv_all S' hC rG le_rfl w0' wr hw st j hj.le).corr S' hC rG le_rfl w0' wr hw hj st.proj
  have key := h12 (M := keep M S) (W := resW S W) (H := resF S H) S'.hM S'.hc S'.th S'.st S'.hok hCK st.legal st.proj w0' kc
    h4 h5 h6 k0 (books S') (fun j hj a ω G => hm j hj a ω G) hN ht hδ 0 hL hL'
  let Y := er (FH.HR.varpi (clockC c.ϱ (expB (R6.CN.thin c a₀) CK Λ)) (1/2) c.ν (FH.HR.dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0) R₀ t)
  let Q : Pack α (keep M S) → Prop := fun x => ∀ ω G z, leg A (x.2.pot.on {z} ω G) ≤ Y
  have key1 : Q (resS S ⟨_,stageJ W (R6.CN.thin c a₀) R₀ H N⟩) := (RQ.stages cov W H (R6.CN.thin c a₀) R₀ N) ▸ (show Q ⟨_,_⟩ from key)
  exact move_thin (W := W) (c := c) a₀ (R₀ := R₀) (H := H) (k := N)
    (fun s => ∀ ω ∈ S, ∀ G z, leg A (s.2.pot.on {z} ω G) ≤ Y) (fun ω hω G z => key1 ⟨ω,hω⟩ G z)
end keep

variable {D : Local}

/-- the start state of the clock recursion -/
theorem start_clk {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {T E : Type} [Fintype T] [Fintype E]
    {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {B : ℝ} {S : Finset E} {I : Set ℝ} {c : Cst} {R₀ : ℝ}
    (hD : D.Good) (hp : Interface.Probes b ε hor d J r ρ τ B) (hI : Carried b ε hor d ρ τ S I) (κ0 : 0 ≤ c.κ) (Tq : Set (HB d J))
    (i1 : ∀ a : (init b ε P hor d J c.κ).ι, ((init b ε P hor d J c.κ).lab a).A ≤ Real.exp (-((R₀/12) * ((init b ε P hor d J c.κ).lab a).m)))
    (i2 : BLe c (FH.B86A.re (init b ε P hor d J c.κ) fun a => Real.exp (-((R₀/12) * ((init b ε P hor d J c.κ).lab a).m))) (c.lam R₀ 0) 1)
    (hm : ∀ a : (init b ε P hor d J c.κ).ι, ∫⁻ ω, er (FH.AR.tilt c.κ 18 1 (gtF D ε) J a.1 ω) * marks I (mk1 b ε hor d) ω ∂(FH.AR.nu (Ysy b ε hor d) (P.τ * P.μ) 1 J a.1) ≤
      er (4 * a.1.card * Real.exp (-((R₀/12) * a.1.card))) * volume I) (W : InnerJ (Coord T (Pl d) E) (keep (pmC d J P hor) Tq)) :
    Clk (M := keep (pmC d J P hor) Tq) (evs (T := T) (X := Pl d) S) (volume I) c R₀ 0
      (stageJ W c R₀ (resF Tq (primaryJ b ε P hor d J c.κ r τ 0)) 0).pot (stageJ W c R₀ (resF Tq (primaryJ b ε P hor d J c.κ r τ 0)) 0).fam
      (fun a : (init b ε P hor d J c.κ).ι => Real.exp (-((R₀/12) * ((init b ε P hor d J c.κ).lab a).m))) (16*B) := by
  refine ⟨by linarith [hp.one],i1,i2,fun a => start_lab hD hp hI κ0 Tq a (hm a),fun ω G z => ?_⟩
  refine le_trans (le_of_eq ?_) (zero_le _)
  exact ENNReal.tsum_eq_zero.2 fun a => a.elim

/-- exponent of the growth, before R₀ -/
def h9B (c : Cst) (A B K : ℝ) : ℝ := expB (R6.CN.thin c A) (8*K+4*B) (16*B)
/-- the constant of (H12), before R₀ -/
def h9C (c : Cst) (A B K : ℝ) : ℝ := clockC c.ϱ (h9B c A B K)
/-- the rate of (H12) -/
def h9e (c : Cst) (R₀ : ℝ) : ℝ := FH.HR.dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0

theorem h9e_lim (c : Cst) (hc : c.Ok) : Tendsto (h9e c) atTop (nhds 0) := by
  have rh : 1 < c.ϱ := by linarith [hc.r.1]
  have cv := hc.v
  exact lim (C := jetC c.Cv 0) (by unfold jetC; positivity) hc.n.1 rh 67 0

theorem h9C_pos (c : Cst) (hc : c.Ok) (A B K : ℝ) : 0 < h9C c A B K := by
  have rh : 1 < c.ϱ := by linarith [hc.r.1]
  exact lt_of_lt_of_le (by linarith [budget_one rh]) (le_max_right _ _)

set_option maxHeartbeats 4000000 in
theorem h12T (hD : D.Good) (b : SBas D) (c : Cst) (hc : c.Ok) (h4C : 69984 * c.Cv^2 ≤ c.C4) (A B K m₀ : ℝ) (hA : 0 ≤ A) (hB1 : 1 ≤ B)
    (hK : 0 ≤ K) (hm : 0 ≤ m₀) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ →
      ∀ (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → ε ≤ Real.exp (-R₀) → |P.τ * P.μ| ≤ m₀ →
      3 * P.σ ≤ 1 → 0 ≤ P.τ → cC3 P ≤ K → Even d → 4 ≤ d → 2 ≤ J →
      ∀ N, 0 < N → RQ.EarlierT b ε P hor d J c R₀ A N →
      ∀ (T E : Type) [Fintype T] [Fintype E] (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
      Interface.Probes b ε hor d J r ρ τ B →
      ∀ (S : Finset E) (I : Set ℝ) (k : ℕ) (t : ℝ), k < J → I ⊆ Set.Icc (k:ℝ) (k+1) → Carried b ε hor d ρ τ S I → 0 ≤ t → volume I = er t →
      ∀ ω ∈ NP.General.chosen 0 d J, ∀ G z,
        Interface.oneEvent d ((Interface.potN b ε P hor d J c R₀ r ρ τ N).on {z} ω G) S ≤
          FH.HR.varpi (h9C c A B K) (1/2) c.ν (h9e c R₀) R₀ t := by
  have hc' := R6.CN.thin_ok hc hA
  have cv := hc.v
  obtain ⟨Ra,ha1,H⟩ := FH.W13.scalars hc' 67 (FH.W13.Phys.B0 B) R6.c5 (le_max_left _ _)
  let C := max 1 (cW c.Cv B)
  obtain ⟨Rb,hb1,Hb⟩ := FH.R6.CN.thr (R6.CN.thin c A) R6.c5 hc'
  obtain ⟨Rc,hc1,Hc⟩ := initial b hD (R6.CN.thin c A) hc' 0 m₀ hm
  obtain ⟨cm,cm0,Hm⟩ := mark_cell hD b
  obtain ⟨Rd,Hd⟩ := eventually_atTop.1 (large (jetC c.Cv 0) (67+9+(0:ℕ)) hc.n.1)
  obtain ⟨Re,He⟩ := eventually_atTop.1 (large (budget c.ϱ * (729*c.Cv)) 3 (v := 3) (by norm_num))
  let Rf := 2*(66*c.κ + Real.log ((1+m₀)/cm))
  refine ⟨max (max (max Ra Rb) (max Rc Rd)) (max (max Re Rf) (max 5 (FH.W13.absorb (R6.CN.thin c A) (FH.W13.growth (C+8*c.Cv))))),
    ha1.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))),fun R₀ hR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨⟨rA,rB⟩,rC,rD⟩,⟨rE,rF⟩,r5,rG⟩ := hR
  obtain ⟨h,h0,HS⟩ := H R₀ rA
  intro ε P hor d J _ _ e0 eR hP hσ hτ hK' hd h4 hJ N hN he T E _ _ r ρ τ hp S I k t hk hIk hI ht hv ω hω G z
  have v := he 0 hN
  have cov := NP.General.cover 0 d J P hor
  have S' := HS (M := keep (pmC d J P hor) (NP.General.chosen 0 d J)) (mGB d J) (moves _ _ KiB)
    (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (agrees _ _ agB) (fam _ (init b ε P hor d J c.κ)) N v.md v.hk
    fun j hj => by rw [stage_thin]; exact (he j hj).st
  have hw : ∀ j < N, Weights C (Cst.Rj (R6.CN.thin c A) R₀ j) KiB (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (inside P hor d J r ρ 0) :=
    fun j hj => FH.W13.Phys.weights hp hσ (by omega) (zero_le_one.trans hc.v) (fun a u hu => v.md.geo.ball_card a u hu)
      (FH.R6.Rj1 hc' v.th.h1 j) (le_max_right _ _)
  have st := FH.W13.Phys.start (P := P) (J := J) hD e0 hd h4 (FH.B86S.slack_ok hc).1 hp
  rw [← h0] at st
  -- the corrections of the restricted recursion
  have w0 := inside_proj P hor d J r ρ
  have wr := FH.W13.Phys.in_reg (P := P) hp
  let Tq := NP.General.chosen 0 d J
  let W := inside P hor d J r ρ 0
  -- the clock of the kernel
  have hKC : kerCK P B ≤ 8*K+4*B := by unfold kerCK; linarith
  have kc : ∀ j < N, KerClock (M := keep (pmC d J P hor) Tq) (Spn (M := pmC d J P hor) (famC (F0B b ε P hor d J c.κ 0))) (resW Tq W)
      (evs (T := T) (X := Pl d) S) (volume I) (8*K+4*B) (Cst.Rj (R6.CN.thin c A) R₀ j) := fun j hj =>
    ker_keep cov.ms (ker_clock hD hτ (FH.R6.Rj1 hc' v.th.h1 j) hKC hp hI)
  -- the start clock
  have hε : ε ≤ cm * Real.exp (-(6*(R₀/12) + 66*c.κ)) / (1+m₀) := by
    refine eR.trans ?_
    have x : 0 < (1+m₀)/cm := by positivity
    calc Real.exp (-R₀) ≤ Real.exp (-(6*(R₀/12) + 66*c.κ) - Real.log ((1+m₀)/cm)) :=
          Real.exp_le_exp.mpr (by simp only [Rf] at rF; linarith)
      _ = _ := by rw [Real.exp_sub, Real.exp_log x]; field_simp
  have κ0 : 0 ≤ c.κ := by have := hc.k; have := le_max_right c.Ccl 0; linarith
  obtain ⟨i1,i2,-⟩ := Hc R₀ rC ε e0 eR P hP hor d J hd h4 0
  have k0 := start_clk (c := R6.CN.thin c A) (R₀ := R₀) (P := P) hD hp hI κ0 Tq i1 (by rw [add_zero] at i2; exact i2)
    (fun a => Hm c.κ (R₀/12) m₀ κ0 (by linarith) hm ε e0 hε P hP hor d J hd h4 hJ a.1 a.2.1 k hk I hI.meas hIk) (resW Tq W)
  have fin := carry (A := evs (T := T) (X := Pl d) S) cov S' (le_max_left _ _) rG w0 (RQ.in_reg wr) (fun i hi => RQ.weights cov (hw i hi)) (RQ.start (S := Tq) st)
    (by linarith : 0 ≤ 8*K+4*B) kc h4C (Hb R₀ rB).2 r5 k0 hN ht hv (Hd R₀ rD) (He R₀ rE) ω hω G z
  rw [leg_real] at fin
  have hd0 : 0 ≤ h9e c R₀ := by
    have r1 : 1 ≤ R₀ := by linarith
    have rh : 0 ≤ c.ϱ := by linarith [hc.r.1]
    refine tsum_nonneg fun j => ?_
    split_ifs
    · have : 0 ≤ jetC c.Cv 0 := by unfold jetC; positivity
      positivity
    · exact le_rfl
  have pos : 0 ≤ FH.HR.varpi (h9C c A B K) (1/2) c.ν (h9e c R₀) R₀ t := FH.HR.D84C.varpi_nonneg (h9C_pos c hc A B K).le hd0 ht
  refine le_trans (le_of_eq ?_) ((ENNReal.ofReal_le_ofReal_iff pos).1 fin)
  unfold Interface.oneEvent evs leg1
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk]
  rfl

#print axioms h12T
end FH.B86T
