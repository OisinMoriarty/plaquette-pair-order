/-
FH.HY_S2B: as FH.HY_S1B, for the family with the spin field: if the field multiplies the coefficients of the starting family by a factor with the properties of Lemma A.11 (`SpinFac`), then `Zrep(0)` with and without the field are both close to the SAME number (`S2_B6`).
The potentials are the same by FH.HY_Sim. NAMED: `CstB6`, `CstLC`, `LCbrS`, (LC_k), `TopR`, as in FH.HY_S1B. No axioms, no `sorry`.
-/
import FH.CN_Stages
import FH.PF_E2
import FH.R6_OutB
import FH.PF_C11e
import FH.SY_Ker
import FH.SY_Adm
import FH.HY_Trace
import FH.HY_Sim
open MeasureTheory FH.C FH.PA FH.R6 FH.HI
open FH.PB hiding stB prefTB prefB
open FHG hiding Fld C17
open FHGR.U FHGR.U.W
open FH.R5 (Start5)
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.HY
open FH.PF
/-- multiplication of the coefficients by a factor that depends on the configuration only -/
def mulF {M : PM} {g : ℝ} (F : Fam M g) (Θ : ∀ a, (F.lab a).Θ₀ → ℝ) : Fam M g := ⟨F.ι, fun a => setL (F.lab a) fun ω G θ s y => (Θ a θ : ℂ) * (F.lab a).f ω G θ s y⟩
/-- the properties of the factor `Θ_u` in Lemma A.11: positive, measurable, exactly 1 if `m_A < N`, and the coefficient with the factor obeys (C3) with the same `A` -/
structure SpinFac {M : PM} {g : ℝ} (F : Fam M g) (κ : ℝ) (N : ℕ) (Θ : ∀ a, (F.lab a).Θ₀ → ℝ) : Prop where
  meas : ∀ a, Measurable (Θ a)
  low : ∀ a, (F.lab a).m < N → ∀ θ, Θ a θ = 1
  bd : ∀ a ω G θ s y, ‖y‖ ≤ 1 / 8 → ‖(Θ a θ : ℂ) * (F.lab a).f ω G θ s y‖ ≤ (F.lab a).A * Real.exp (-(κ * M.kE ((F.lab a).marks θ)))
section gen
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
theorem mulF_sim {F : Fam M g} {κ : ℝ} {N : ℕ} {Θ} (h : SpinFac F κ N Θ) : FSim N F (mulF F Θ) := ⟨Equiv.refl _, fun a => ⟨_, rfl, fun hm => by funext ω G θ s y; show ((Θ a θ : ℝ) : ℂ) * _ = _; rw [h.low a hm, Complex.ofReal_one, one_mul]; rfl⟩⟩
theorem mulF_in5 {F : Fam M g} {N : ℕ} {Θ} {l Cr : ℝ} (h : SpinFac F c.κ N Θ) (i : In5 mG agree c l Cr F) (hy : c.ys ≤ 1 / 8) : In5 mG agree c l Cr (mulF F Θ) := by
  refine ⟨fun a => ?_, i.flag, i.size, i.B⟩
  have o := i.ok a
  haveI := i.flag a
  obtain ⟨gd, g1, g2, g3⟩ := o.gd
  refine ⟨o.conn, o.m1, o.prob, o.inside, o.res, o.dis, o.A0, o.tri, ⟨gd, g1, fun y => ?_, fun θ hθ s hs => ?_⟩, o.mm⟩
  · obtain ⟨h', m, e⟩ := g2 y
    refine ⟨fun p => ((Θ a p.2.1 : ℝ) : ℂ) * h' p, (Complex.measurable_ofReal.comp ((h.meas a).comp (measurable_fst.comp measurable_snd))).mul m, fun θ hθ s hs ω G => ?_⟩
    show ((Θ a θ : ℝ) : ℂ) * _ = ((Θ a θ : ℝ) : ℂ) * _
    rw [e θ hθ s hs ω G]
  · obtain ⟨a1, a2, a3, a4⟩ := g3 θ hθ s hs
    refine ⟨fun p q y hpq => ?_, fun ω G y hyy => ?_, fun ω G => (a3 ω G).const_mul _, fun ω G y => ?_⟩
    · show ((Θ a θ : ℝ) : ℂ) * _ = ((Θ a θ : ℝ) : ℂ) * _
      rw [a1 p q y hpq]
    · have : ((mulF F Θ).lab a).ind ω G s = 1 := by
        haveI : IsEmpty ((mulF F Θ).lab a).nF := i.flag a
        exact ind0 _ _ _ _
      rw [this, mul_one]; exact h.bd a ω G θ s y (hyy.trans hy)
    · show (((Θ a θ : ℝ) : ℂ) * _).im = 0
      rw [Complex.im_ofReal_mul, a4 ω G y, mul_zero]
theorem pre0 {F : Fam M g} {N : ℕ} {Θ} {l Cr : ℝ} (h : SpinFac F c.κ N Θ) (p : FH.R6.CN.Pre5 mG ok agree c R₀ 0 (stage c R₀ F 0).1 (stage c R₀ F 0).2) (i : In5 mG agree c l Cr (mulF F Θ)) (lk : ∀ a, FH.R6.CN.LokS ok ((mulF F Θ).lab a)) :
    FH.R6.CN.Pre5 mG ok agree c R₀ 0 (stage c R₀ (mulF F Θ) 0).1 (stage c R₀ (mulF F Θ) 0).2 := ⟨fun a => ⟨i.ok a, (p.lab a).2⟩, p.pot, p.c17, p.B, lk⟩
theorem two_cmp (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hk : OkC ok) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U U' : Pot M} {F F' : Fam M g} (p : FH.R6.CN.Pre5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys)
    (hT : TopR M ok g U c.r₀ (c.Rj R₀ (j - 1)) c.Ccl c.ccl) (hw0 : ∀ ω, M.w 0 ω = 1) {C : ℝ} (hK : ∀ G, ∫⁻ ω, er (Real.exp ((0:ℝ))) ∂M.mu g G ≤ er (Real.exp (C * Fintype.card M.Cell))) (hs : 1 ≤ M.mu g ∅ Set.univ)
    (s : PSim U U') (p' : FH.R6.CN.Pre5 mG ok agree c R₀ j U' F') (hN' : ∀ a, (U'.sup a).Nonempty) {z z' : ℂ} (e : Zrep U F 0 = z) (e' : Zrep U' F' 0 = z') :
    ∃ Z : ℝ, 0 < Z ∧ ‖z - Z‖ ≤ Z * (Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j))) - 1) ∧ ‖z' - Z‖ ≤ Z * (Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j))) - 1) := by
  have d0 := (del_pos hc h1 j).le
  have hT' : TopR M ok g U' c.r₀ (c.Rj R₀ (j - 1)) c.Ccl c.ccl := by unfold TopR Z00 at *; rw [s.tot]; exact hT
  have a := S1_abs hM hk hc h1 h2 p hN md hT hw0 (K := fun _ => 0) measurable_const hK hs (h := 0) (by rw [abs_zero]; linarith) (by norm_num) fun ω => by rw [Complex.ofReal_zero, mul_zero, e3_zero, hw0]; simp
  have b := S1_abs hM hk hc h1 h2 p' hN' md hT' hw0 (K := fun _ => 0) measurable_const hK hs (h := 0) (by rw [abs_zero]; linarith) (by norm_num) fun ω => by rw [Complex.ofReal_zero, mul_zero, e3_zero, hw0]; simp
  have zz : Z00 M g U' = Z00 M g U := by unfold Z00; rw [s.tot]
  dsimp only at a b
  rw [zz] at b; rw [e] at a; rw [e'] at b
  exact ⟨_, a.1, a.2.1, b.2.1⟩
end gen
theorem mom0 {d J : ℕ} [NeZero d] [NeZero J] {P : FH.Params} (hτ : 0 ≤ P.τ) (hμ : |P.μ| ≤ 1) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (G : Finset (MkB d J)) :
    ∫⁻ ω : HB d J, er (Real.exp (0:ℝ)) ∂muB P J g G ≤ er (Real.exp (Cm P.τ * (d ^ 2 * J))) := by
  refine (lintegral_mono fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)).trans (mom_all hτ hμ g0 g1 G)
  exact Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
/-- The separated local estimate depends only on the restricted potential. -/
theorem lcrS_sim {M : PM} {g : ℝ} {ok : Finset M.Cell → ML M → Prop} {R r₀ K Ccl ccl Clow : ℝ} {U U' : Pot M}
    (h : PSim U U') (l : FH.R6.CN.LCrS M ok g R U r₀ K Ccl ccl Clow) : FH.R6.CN.LCrS M ok g R U' r₀ K Ccl ccl Clow := by
  refine ⟨?_, ?_⟩
  · rw [h.on]; exact l.C12
  · rw [h.on]; exact l.C13
set_option maxHeartbeats 2000000 in
theorem S2_B6 : ∃ Cf : ℝ → ℝ, ∀ [FHGR.U.Item3] {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 t4 : Fix3 → Thr},
    CstB6 Cf D cst t1 → FH.CN.CstLC D cst t1 → FH.CN.LCbrS D b cst rk t4 → ∀ Clow > 0, ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m S : ℝ) (i : ℕ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → FHG.Sub (FH.P.modelP0 D) q.ε μ m → |μ| ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    (∀ k ≤ i, LC2 rk (FH.P.modelP D (prefB D b cst)) F q μ m k 0 (q.Λ + 1) 1 Clow) →
    ∀ k ≤ i + 1, ∀ hor : Bool, TopR (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0))) 0 (stB D b cst F q μ m d J hor 0 k).1 (cq cst F q).r₀ ((cq cst F q).Rj q.R₀ (k - 1)) (cq cst F q).Ccl (cq cst F q).ccl →
    2 ^ k ≤ J → ∀ Θ, SpinFac (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0)) (cq cst F q).κ J Θ → ∃ Z : ℝ, 0 < Z ∧
      ‖Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0)) 0 - Z‖ ≤ Z * (Real.exp (Fintype.card (RC d J) * Real.exp (-((cq cst F q).lam q.R₀ k * 2 ^ k))) - 1) ∧
      ‖Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ 0)) Θ) 0 - Z‖ ≤ Z * (Real.exp (Fintype.card (RC d J) * Real.exp (-((cq cst F q).lam q.R₀ k * 2 ^ k))) - 1) := by
  classical
  have A : ∀ Cv : ℝ, ∃ C₄₀ : ℝ, 1 ≤ Cv → _ := fun Cv => by
    by_cases hv : 1 ≤ Cv
    · obtain ⟨a, h⟩ := FH.R6.CN.pre6 Cv hv; exact ⟨a, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hv⟩
  choose Cf A using A
  refine ⟨fun Cv => max (Cf Cv) (69984 * Cv ^ 2), fun {_ D} hD {b cst rk t1 t4} h1 hLC h4 Clow hCl => ?_⟩
  obtain ⟨t2, h2⟩ := inpC hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv, hv8, h1⟩ := h1
  have H := A Cv (by linarith)
  let lw : FH.C.Cst → FH.C.Cst := fun c => { c with Clow := Clow + 1 }
  let G : FH.C.Cst → Prop := fun c => c.Ok ∧ c.Cv = Cv ∧ Cf Cv ≤ c.C4
  let R : FH.C.Cst → ℝ := fun c => if h : G (lw c) then (H (lw c) c5 14 h.1 h.2.1 h.2.2).choose else 0
  let E2 : FH.C.Cst → ℝ := fun c => if h : c.Ok then (e2_small h 1 one_pos).choose else 0
  let T : FH.C.Cst → ℝ := fun c => max (2 * c.C4) (max (2 * |c5|) (3 * (8 * |c5| * (Csh (lw c) + 1) + 16 * c.Cv)))
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ((t4 F).sup ⟨0, fun a b r e => max (max (R (cst F a b r e)) (T (cst F a b r e))) (E2 (cst F a b r e)), 1, one_pos⟩), fun F hF hτ q hq μ m S i hS hi hs hμ1 d J _ _ ed eJ hd hJ hl k hki hor hTop hkJ => ?_⟩
  obtain ⟨C4, h4', h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨c1, c2, c3⟩, e1, e2, -, -, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hcdef
  have hG : G (lw c) := ⟨⟨c1.c0, c1.k, c1.v, c1.K1, c1.r, c1.n, c1.P, c1.s, ⟨c1.pos.1, by positivity, c1.pos.2.2⟩⟩, c2, by show Cf Cv ≤ c.C4; rw [c3]; exact (le_max_left _ _).trans h4'⟩
  have g0 : (0:ℝ) ≤ 0 := le_rfl
  have g1 : (0:ℝ) ≤ 1 := zero_le_one
  have hRT0 : max (max (R c) (T c)) (E2 c) ≤ q.R₀ := hq.right.right.R.2
  have hRT := (le_max_left _ _).trans hRT0
  have hE2 := (le_max_right _ _).trans hRT0
  have eE2 : E2 c = (e2_small c1 1 one_pos).choose := dif_pos c1
  rw [eE2] at hE2
  have e2le := (e2_small c1 1 one_pos).choose_spec.2 q.R₀ hE2 k
  have hR : R c ≤ q.R₀ := (le_max_left _ _).trans hRT
  have hT := (le_max_right _ _).trans hRT
  have hR' : R c = (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose := dif_pos hG
  obtain ⟨r1, H⟩ := (H (lw c) c5 14 hG.1 hG.2.1 hG.2.2).choose_spec
  rw [hR'] at hR
  have R1 : 1 ≤ q.R₀ := r1.trans hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have th : Th (lw c) c5 q.R₀ := ⟨R1, (le_max_left _ _).trans hT, (le_max_left _ _).trans ((le_max_right _ _).trans hT), (le_max_right _ _).trans ((le_max_right _ _).trans hT)⟩
  obtain ⟨md, inp⟩ := h2 F hF hτ q hq.left.left hq.left.right μ m S i 0 hS hi hs g0 g1 d J hor ed eJ hd hJ
  have lcp := h4 Clow hCl F hF hτ q hq.right.left (hLC F hF hτ q hq.left.left) μ m S i 0 hS hi hs g0 g1 d J hor ed eJ hd hJ hl
  have ne0 : ∀ a, ((famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)).lab a).S.Nonempty := fun a => (inp.ok a).conn.1
  have per : 200 * (lw c).Rj q.R₀ i ≤ (pmC d J (Pm' D F q μ m) hor).per := by
    show 200 * c.Rj q.R₀ i ≤ min (d : ℝ) (J : ℝ)
    rw [eR]; exact le_min hd hJ
  have LL : ∀ k ≤ i, FH.R6.CN.LCrS (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) 0 ((lw c).Rj q.R₀ k) (stage (lw c) q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) k).1 (lw c).r₀ (lw c).K (lw c).Ccl (lw c).ccl (lw c).Clow :=
    fun k hk => by rw [stage_low]; exact lcp k hk
  have pre := H q.R₀ hR (pmC d J (Pm' D F q μ m) hor) (mGB d J) KiB 0 agB (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) i (md.lw (Clow + 1)) (spn_ok _ ne0) (inp.lw (Clow + 1)) (fun a => FH.CN.spn_lokS _ (fun a => inp.flag a) a) per LL
  have pr : FH.R6.CN.Pre5 (mGB d J) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) agB c q.R₀ k (stB D b cst F q μ m d J hor 0 k).1 (stB D b cst F q μ m d J hor 0 k).2 := by
    have := pre k hki; rw [stage_low] at this
    exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
  have ri : 1 ≤ FHG.Rj F q i := by rw [← eR]; exact one_le_mul_of_one_le_of_one_le R1 (one_le_pow₀ (by linarith [c1.r.1]))
  have d4 : 4 ≤ d := by have : (4:ℝ) ≤ d := by linarith
                        exact_mod_cast this
  have h69 : 69984 * (lw c).Cv ^ 2 ≤ (lw c).C4 := by show 69984 * c.Cv ^ 2 ≤ c.C4; rw [c2, c3]; exact (le_max_right _ _).trans h4'
  have m5 := md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) hor g0 g1 c1.s.2.2
  have tr : ∀ y : FH.C.Fld, ‖y‖ ≤ c.del q.R₀ k → Zrep (stB D b cst F q μ m d J hor 0 k).1 (stB D b cst F q μ m d J hor 0 k).2 y = Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) y := fun y hy => by
    have e := FH.PF.CN.C_5_all (md.lw (Clow + 1)) hG.1 th (spn_ok _ ne0) h69 (md5C (P := Pm' D F q μ m) (d := d) (J := J) (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ) hor g0 g1 hG.1.s.2.2) _ i per LL (fun k hk => pre k (hk.trans (Nat.le_succ i))) k hki y hy
    rw [stage_low] at e; exact e
  have hN : ∀ a, ((stB D b cst F q μ m d J hor 0 k).1.sup a).Nonempty := stage_ne md c1 R1 _ k
  have h2C : 2 * c.C4 ≤ q.R₀ := th.h2
  have dp := del_pos c1 R1 k
  have τ0 : 0 ≤ (Pm' D F q μ m).τ := (hτ ▸ hD.τpos.le : 0 ≤ F.X.P₀.τ)
  have V : (Fintype.card (RC d J) : ℝ) = 4 * (d ^ 2 * J) := by
    show ((Fintype.card ((Pl d × Fin J) × Option (Fin 3)) : ℕ) : ℝ) = _
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]; push_cast; ring
  have V0 : (0:ℝ) ≤ d ^ 2 * J := by positivity
  have eτ : (Pm' D F q μ m).τ = D.τ := hτ
  have Cm0 : 0 ≤ Cm D.τ := by unfold Cm; have := hD.τpos; positivity
  have momK : ∀ G, _ := fun G => (mom0 (d := d) (J := J) τ0 (show |(Pm' D F q μ m).μ| ≤ 1 from hμ1) g0 g1 G).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by
      show Cm (Pm' D F q μ m).τ * (d ^ 2 * J) ≤ Cm D.τ * (Fintype.card (RC d J) : ℝ)
      rw [V, eτ]; exact mul_le_mul_of_nonneg_left (by linarith) Cm0)))
  -- the family with the spin field
  intro Θ hΘ
  have sm := sim_stage (mulF_sim hΘ) c q.R₀
  have inp' : In5 (mGB d J) agB c (c.lam q.R₀ 0) 14 (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) := mulF_in5 hΘ inp c1.s.2.2
  have lok' : ∀ a, FH.R6.CN.LokS (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) ((mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ).lab a) := by
    intro a
    have ha := FH.CN.spn_lokS (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) (fun a => inp.flag a) a
    exact ⟨fun ω G θ s y h => ha.1 ω G θ s y (right_ne_zero_of_mul h), fun ω G θ s y h => ha.2 ω G θ s y (right_ne_zero_of_mul h)⟩
  have p2 : ∀ k' ≤ k, 2 ^ k' ≤ J := fun k' h => (Nat.pow_le_pow_right (by norm_num) h).trans hkJ
  have Lu : ∀ k' ≤ k - 1, k' ≤ i → FH.R6.CN.LCrS (pmC d J (Pm' D F q μ m) hor) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) 0 ((lw c).Rj q.R₀ k') (stage (lw c) q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) k').1 (lw c).r₀ (lw c).K (lw c).Ccl (lw c).ccl (lw c).Clow :=
    fun k' h h' => by rw [stage_low]; exact lcrS_sim (sm k' (p2 k' (by omega))).1 (lcp k' h')
  rcases Nat.eq_zero_or_pos k with k0 | k0
  · subst k0
    have pr' : FH.R6.CN.Pre5 (mGB d J) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) agB c q.R₀ 0 (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) 0).1 (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) 0).2 := pre0 hΘ pr inp' lok'
    exact two_cmp md (spn_ok _ ne0) c1 R1 h2C pr hN m5 hTop (fun ω => w_0 (J := J) _ hor ω.1) momK (static_low (d := d) (J := J) _ 0) (sm 0 (p2 0 le_rfl)).1 pr' (stage_ne md c1 R1 _ 0) (tr 0 (by rw [norm_zero]; exact dp.le)) rfl
  · have per' : 200 * (lw c).Rj q.R₀ (k - 1) ≤ (pmC d J (Pm' D F q μ m) hor).per := (mul_le_mul_of_nonneg_left (Rj_mon c1 R1 (by omega : k - 1 ≤ i)) (by norm_num)).trans per
    have pre' := H q.R₀ hR (pmC d J (Pm' D F q μ m) hor) (mGB d J) KiB 0 agB (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) (k - 1) (md.lw (Clow + 1)) (spn_ok _ ne0) (inp'.lw (Clow + 1)) lok' per' (fun k' h => Lu k' h (by omega))
    have pr' : FH.R6.CN.Pre5 (mGB d J) (Spn (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0))) agB c q.R₀ k (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) k).1 (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) k).2 := by
      have := pre' k (by omega); rw [stage_low] at this
      exact ⟨this.lab, this.pot, this.c17, this.B, this.okm⟩
    have tr' : Zrep (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) k).1 (stage c q.R₀ (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) k).2 0 = Zrep (Pot.zero (pmC d J (Pm' D F q μ m) hor)) (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) 0 := by
      have e := FH.PF.CN.C_5_all (md.lw (Clow + 1)) hG.1 th (spn_ok _ ne0) h69 (md5C (P := Pm' D F q μ m) (d := d) (J := J) τ0 hor g0 g1 hG.1.s.2.2) (mulF (famC (F0B b q.ε (Pm' D F q μ m) hor d J c.κ 0)) Θ) (k - 1) per' (fun k' h => Lu k' h (by omega)) (fun k' hk' => pre' k' (hk'.trans (Nat.le_succ _))) k (by omega) 0 (by rw [norm_zero]; exact dp.le)
      rw [stage_low] at e; exact e
    exact two_cmp md (spn_ok _ ne0) c1 R1 h2C pr hN m5 hTop (fun ω => w_0 (J := J) _ hor ω.1) momK (static_low (d := d) (J := J) _ 0) (sm k (p2 k le_rfl)).1 pr' (stage_ne md c1 R1 _ k) (tr 0 (by rw [norm_zero]; exact dp.le)) tr'
end FH.HY
#print axioms FH.HY.S2_B6
