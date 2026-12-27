/-
C86Q_Law. `FH.Q84.Law` for the concrete path of FH/C86Q_Path.lean.

  law_at    one point, given the constants c and the stages `Earlier`
  law_call  the parameters of the call site: c = cq cst F q, P = Pm' D F q μ m,
            the rate F.νt of the field (from `CstB6`), all thresholds in one Thr

CONDITIONAL. The hypotheses that are not proved in the tree are collected in
`Rest` (LocalC is a condition on the data q, H9w is (H12), Exact and
ExactBounds are the operator side of H.7), besides the named inputs of
`C86P.Physical.region` (`LCbrS`, `CY.Assured`).
Discharged here by name: Moments, Measured, EffInt (W13_Need.lane_b), Located
(C86Q_Local.locatedL), H8 (B86T_Phys.h8u, h8), the law is a probability
measure (W13_Law.law_ok).
-/
import FH.C86Q_Book
import FH.C86Q_Local
import FH.C86P_Region
import FH.B86T_Phys
import FH.Q84_Assembly

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open FH.HR (dlt)
open FH.B86T (jetC Large)
open FH.W13.Repairs (LocalC)

/-! ### the small quantity δ -/

/-- δ of `Law`: the two uses of (H8), and the δ₀ of (H12) -/
def small (c : Cst) (e : ℝ) (R₀ : ℝ) : ℝ :=
  max e (max (dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0) (4 * 2^10 * dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10))

theorem jetC_nn {c : Cst} (hc : c.Ok) (k : ℕ) : 0 ≤ jetC c.Cv k := by
  have := hc.v
  unfold jetC; positivity

theorem small_lim {c : Cst} (hc : c.Ok) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun R₀ => small c (e R₀) R₀) atTop (𝓝 0) := by
  have r1 : 1 < c.ϱ := by linarith [hc.r.1]
  have h0 : Tendsto (fun R₀ => dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0) atTop (𝓝 0) := FH.B86T.lim (jetC_nn hc 0) hc.n.1 r1 67 0
  have h1 : Tendsto (fun R₀ => dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10) atTop (𝓝 0) := FH.B86T.lim (jetC_nn hc 10) hc.n.1 r1 67 10
  have h2 := h1.const_mul (4 * 2^10 : ℝ)
  rw [mul_zero] at h2
  have := he.max (h0.max h2)
  simpa only [small, max_self] using this

theorem dlt_nn {C v r R : ℝ} {i k : ℕ} {D : ℝ} (hC : 0 ≤ C) (hR : 0 ≤ R) (hr : 0 ≤ r) : 0 ≤ dlt C D v r R i k := by
  unfold FH.HR.dlt
  refine tsum_nonneg fun j => ?_
  split
  · have : 0 ≤ R * r^j := by positivity
    positivity
  · exact le_rfl

theorem small_nn {c : Cst} (hc : c.Ok) {e R₀ : ℝ} (hR : 1 ≤ R₀) : 0 ≤ small c e R₀ :=
  (dlt_nn (jetC_nn hc 0) (by linarith) (by linarith [hc.r.1])).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- (H12) is monotone in δ₀ -/
theorem H9w.mono {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ : ℝ} {N : ℕ}
    {q : Couplings b ε hor d} {h₂ : 2 ≤ d} {Cs e e' : ℝ} (h : H9w b ε P hor d J c R₀ N q h₂ Cs e) (he : e ≤ e') :
    H9w b ε P hor d J c R₀ N q h₂ Cs e' := by
  intro k hk i s t a1 a2 a3 a4 n x a5 a6 a7 ω G z
  refine (h k hk i s t a1 a2 a3 a4 n x a5 a6 a7 ω G z).trans ?_
  unfold FH.HR.varpi
  exact add_le_add_left (min_le_min_right _ he) _

/-! ### what remains open -/

/-- The inputs that are not proved in the tree, at one point and for one
family of couplings q. M is microscopic, Cs and e come from (H12).
* `local_` a condition on the data q, needed for `Located`;
* `h9` (H12) for the three channels of one bond: INPUT (group A of H.13 (modules W13_*, W13L_*));
* `exact_` H.7 with the exact trace and its responses: INPUT;
* `eta` the size of the H.7 error: INPUT with it. -/
structure Rest {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs e M η : ℝ) : Prop where
  local_ : LocalC q
  h9 : H9w b ε P hor d J c R₀ N q h₂ Cs e
  exact_ : ∀ k < J, ∃ X : FH.HR.D84P.Responses d,
    Exact b ε hor d q h₂ P J c R₀ N k η X ∧ FH.HR.D84P.ExactBounds X M
  eta : η ≤ (Nn d ^ 40)⁻¹

/-! ### the law -/

set_option maxHeartbeats 1000000 in
/-- **`Q84.Law` for the concrete path**, conditional on `Rest` and `Earlier`.
Q is one law per point: no f, no offset d occurs in it. -/
theorem law_at {D : Local} (hD : D.Good) (c : Cst) (hc : c.Ok) (A : ℝ) (hA : 0 ≤ A) :
    ∃ R₁ : ℝ, 1 ≤ R₁ ∧ ∀ R₀, R₁ ≤ R₀ → ∀ (ε : ℝ) (b : SBas D) (P : Params) (hor : Bool)
      (d J : ℕ) [NeZero d] [NeZero J], 0 < ε → 3 * P.σ ≤ 1 → 0 ≤ P.τ → Even d → 4 ≤ d →
      ∀ N, 0 < N → Earlier b ε P hor d J c R₀ A N →
      ∀ (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs e M η : ℝ), 2 ≤ M → Rest b ε P hor d J c R₀ N q h₂ Cs e M η →
      ∀ (β μ : ℝ), β = D.τ * J → ∀ r : FH.Q84.Rates, r.Cs = Cs → r.cs = 1/2 → 3 ≤ r.shifts →
      ∃ B : FH.J86.Book d J (Lab' b ε P hor d J c R₀ N),
        FH.Q84.Law D ⟨R₀, ε, d, β, μ⟩ (path b ε P hor d J c R₀ N q h₂) B (FH.J86.E.nearby J) M c.ν (small c e R₀) η r := by
  obtain ⟨R1,r1,H1⟩ := FH.W13.Phys.lane_b hD c hc A hA
  obtain ⟨R2,_,H2⟩ := locatedL hD c hc A hA
  obtain ⟨R3,_,H3⟩ := FH.B86T.Phys.h8u hD c hc A 8 hA (by norm_num)
  obtain ⟨R4,_,H4⟩ := FH.B86T.Phys.h8 hD c hc A 8 hA
  obtain ⟨R5,_,H5⟩ := FH.W13.Phys.stages hD c hc A 8 hA
  obtain ⟨R6,h6⟩ := eventually_atTop.1 (FH.B86T.large (jetC c.Cv 0) (67+9+(0:ℕ)) hc.n.1)
  obtain ⟨R7,h7⟩ := eventually_atTop.1 (FH.B86T.large (jetC c.Cv 10) (67+9+(10:ℕ)) hc.n.1)
  refine ⟨max R1 (max R2 (max R3 (max R4 (max R5 (max R6 R7))))), r1.trans (le_max_left _ _), ?_⟩
  intro R₀ hR ε b P hor d J _ _ e0 hσ hτ hd h4 N hN he q h₂ Cs e M η hM hr β μ hβ r hCs hcs hsh
  simp only [max_le_iff] at hR
  obtain ⟨g1,g2,g3,g4,g5,g6,g7⟩ := hR
  have hR1 : 1 ≤ R₀ := r1.trans g1
  obtain ⟨hm,hs,hi⟩ := H1 R₀ g1 ε b P hor d J e0 hσ hτ hd h4 N hN he
  have hloc : Located b ε hor d q h₂ P J c R₀ N := fun F k e => H2 R₀ g2 ε b P hor d J e0 hσ hd h4 N he q h₂ hr.local_ F k e
  obtain ⟨f,hf,hf8⟩ := H3 R₀ g3 ε b P hor d J e0 hσ hd h4 N he
  have h8 : AllH8 b ε P hor d J c R₀ N := by
    obtain ⟨h,H⟩ := H4 R₀ g4
    exact fun r ρ τ hp => (H ε b P hor d J e0 hσ hd h4 N he _ _ r ρ τ hp).2.2.2
  have hp0 := FH.B86T.Phys.none_probes b ε hor d J (B := 8) (by norm_num)
  have hprob : IsProbabilityMeasure (Interface.law b ε P hor d J c R₀ N) := by
    obtain ⟨h,_,o⟩ := H5 R₀ g5
    exact (FH.W13.Phys.law_ok hτ (o ε b P hor d J e0 hσ hd h4 _ _ _ _ _ hp0 N hN he)).2
  have hf0 : ∀ a, 0 ≤ f a := fun a =>
    (Jet.mass_nn _).trans (hf _ _ _ hp0 a (Classical.choice (by haveI := hprob; exact (Interface.law b ε P hor d J c R₀ N).nonempty_of_neZero)) ∅)
  set δ := small c e R₀ with hδ
  have δ0 : 0 ≤ δ := small_nn hc hR1
  have h9 := hr.h9.mono (le_max_left e _ : e ≤ δ)
  have hd0 : dlt (jetC c.Cv 0) 67 c.ν c.ϱ R₀ 0 0 ≤ δ := (le_max_left _ _).trans (le_max_right _ _)
  have hd10 : 4 * 2^10 * dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10 ≤ δ := (le_max_right _ _).trans (le_max_right _ _)
  have C0 : 0 ≤ Cs := hCs ▸ r.Cs_pos.le
  have eff (k : ℕ) : AllEff b ε P hor d J c R₀ N q h₂ k := fun n x δ' hp ch =>
    hi q h₂ _ _ k (part_probes q h₂ hD k n x hp.mono ch)
  refine ⟨book f hf0, ?_⟩
  refine ⟨hβ, fun k hk => wf q h₂ hD he hm hloc h9 hc.n.1 δ0 C0 hs hprob hk, fun i k γ => count_nn q h₂ i k γ,
    left q h₂ hD he hm hloc h9 hc.n.1 δ0 C0, hr.eta, fun k hk => ?_, fun k hk i s t a1 a2 a3 a4 => ?_, ?_, ?_, fun k hk => ?_⟩
  · obtain ⟨X,hX,hX'⟩ := hr.exact_ k hk
    exact probes q h₂ hD he hm hs hloc h8 (h6 R₀ g6) h9 hc.n.1 δ0 C0 hR1 hk (eff k) hX hX' hM hd0
  · rw [hCs, hcs]
    exact Eventually.of_forall fun γ => modulus q h₂ hD he hm hloc h9 hk i s t a1 a2 a3 a4 γ
  · intro z s
    refine (book_h8 f hf0 (δ := dlt (jetC c.Cv 10) 67 c.ν c.ϱ R₀ 0 10) (fun z S hS =>
      hf8 10 0 z S (h7 R₀ g7) fun a ha => ⟨Nat.zero_le _, hS a ha⟩) z s).trans hd10
  · exact (FH.J86.E.nearby_card J).trans hsh
  · exact time_law q h₂ hD he hm hk

/-! ### the call site -/

open FH.CN (LCbrS CstLC)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {Cl : ℝ} {t1 t4 : Fix3 → Thr}

/-- the threshold of `law_at` as a function of the constants -/
def lawR (D : Local) (hD : D.Good) (A : ℝ) (hA : 0 ≤ A) (c : Cst) : ℝ :=
  if hc : c.Ok then (law_at hD c hc A hA).choose else 1

omit [FHGR.U.Item3] in
theorem sigma_fix (h : F.Ok) (q : Par) (μ m : ℝ) : 3 * (Pm' D F q μ m).σ ≤ 1 := by
  have e : (Pm' D F q μ m).σ = F.X.P₀.σ := rfl
  rw [e]
  have h4 := h.x.g4; have h1 := h.x.g11
  linarith [h1.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1]

set_option maxHeartbeats 1000000 in
/-- **`Q84.Law` with the parameters of `R8_All`**: the constants `cq cst F q`,
the actual `Pm'`, the rate `F.νt` of the field. `CstB6` is explicit: it gives
c.ν = F.νt. Everything else that is assumed is `Rest` and the hypotheses of
`C86P.Physical.region`. -/
theorem law_call (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1) (hLC : CstLC D cst t1) (h4 : LCbrS D b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d n : ℕ) [NeZero d] [NeZero (2*d*n)] (hor : Bool), 0 < N →
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m → Even d →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ (2*d*n : ℕ)) →
      (∀ i < N, CY.Assured rk (CY.source b cst) F q Cl μ m 0 i) →
      let P := Pm' D F q μ m
      let c := cq cst F q
      ∀ (w : Couplings b q.ε hor d) (h₂ : 2 ≤ d) (Cs e M η : ℝ), 2 ≤ M →
      Rest b q.ε P hor d (2*d*n) c q.R₀ N w h₂ Cs e M η →
      ∀ β : ℝ, β = D.τ * (2 * d * n) → ∀ r : FH.Q84.Rates, r.Cs = Cs → r.cs = 1/2 → 3 ≤ r.shifts →
      ∃ (α : Type) (_ : Countable α) (B : FH.J86.Book d (2*d*n) α),
        FH.Q84.Law D ⟨q.R₀, q.ε, d, β, μ⟩ (path b q.ε P hor d (2*d*n) c q.R₀ N w h₂) B (FH.J86.E.nearby (2*d*n))
          M F.νt (small c e q.R₀) η r := by
  have hA : 0 ≤ Cl + 1 := by linarith
  obtain ⟨t0,H0⟩ := region (b := b) (rk := rk) hD h1 hLC h4 hCl hF hτ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,_,h1⟩ := h1 F hF hτ
  refine ⟨((t1 F).sup t0).sup ⟨0,fun a l r e => lawR D hD (Cl+1) hA (cst F a l r e),1,zero_lt_one⟩, ?_⟩
  intro q hq μ m S N d n _ _ hor hN hS hi hs ed hsize hl P c w h₂ Cs e M η hM hr β hβ r r1 r2 r3
  obtain ⟨⟨⟨hc,_,_⟩,_,hν,_⟩,_⟩ := h1 q hq.left.left
  have eJ : Even (2*d*n) := ⟨d*n, by ring⟩
  have he := H0 q hq.left.right μ m S N d (2*d*n) hor hS hi hs ed eJ hsize hl
  have hc' : c.Ok := hc
  have hR : (law_at hD c hc' (Cl+1) hA).choose ≤ q.R₀ := by
    have a := hq.right.R.2
    have b' : lawR D hD (Cl+1) hA c ≤ q.R₀ := a
    unfold lawR at b'
    rwa [dif_pos hc'] at b'
  have hsp := (law_at hD c hc' (Cl+1) hA).choose_spec
  have hR1 : 1 ≤ q.R₀ := hsp.1.trans hR
  have hd4 : 4 ≤ d := by
    have a := (hsize 0 hN).1
    have a' : FHG.Rj F q 0 = q.R₀ := by simp [FHG.Rj]
    rw [a'] at a
    have : (4:ℝ) ≤ d := by linarith
    exact_mod_cast this
  have ht : 0 ≤ P.τ := by
    have : P.τ = D.τ := by first | rfl | exact hτ
    rw [this]; exact hD.τpos.le
  obtain ⟨B,hB⟩ := hsp.2 q.R₀ hR q.ε b P hor d (2*d*n) hq.right.e.1 (sigma_fix hF.ok q μ m) ht ed hd4 N hN he
    w h₂ Cs e M η hM hr β μ (by rw [hβ]; push_cast; ring) r r1 r2 r3
  have hν' : c.ν = F.νt := hν
  rw [hν'] at hB
  exact ⟨_, lab_countable, B, hB⟩

omit [FHGR.U.Item3] in
/-- the inputs of `Rest` that concern one point say nothing about f and d; δ
tends to 0 at fixed (Df,Λ,r₀,ε₀), as `Q84.Inputs` asks -/
theorem law_delta {F : Fix3} {q : Par} (hc : (cq cst F q).Ok) {e : ℝ → ℝ} (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun R₀ => small (cst F q.Df q.Λ q.r₀ q.ε₀) (e R₀) R₀) atTop (𝓝 0) := small_lim hc he

#print axioms law_at
#print axioms law_call
#print axioms law_delta
end FH.C86Q
