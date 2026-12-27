/-
The field `top` for the actual rank and the actual prefix. Theorem B.13 on the
torus comes from group P84B. Inputs left: `CstB6` (part of the record) and C.10.
-/
import FH.P84T_Final
import FH.P84B_Interface
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.P84R (expW)
open FH.Tm7 (boosted)
open FHG (Fld Fix3 Par Thr Model prm Rj Jd topR)
open FHGR (Hof)
open FHGR.U (Adm3 Loc7)
open FHGR.U.X FHGR.U.W FH.HI FH.PA FH.P FH.R6 FH.T.U
open FH.RiskF (shield)

variable {Cf : ℝ → ℝ} {D : Local} {b : SBas D} {cst : CstF} {t1 : Fix3 → Thr}
local notation "M₀" => modelP D (prefB D b cst)

/-- with unit coefficients the flags are the same tests -/
def unitFlag (F : FHG.Flag) : FHG.Flag := { F with rho := 1 }

theorem unit_ok {r₀ rm : ℝ} {d J : ℕ} {Fl : List FHG.Flag} (h : FHG.FlagsOkT r₀ rm d J Fl) :
    FHG.FlagsOkT r₀ rm d J (Fl.map unitFlag) := by
  refine ⟨?_,?_,?_,List.pairwise_map.2 h.disj,?_⟩ <;> intro F m <;>
    obtain ⟨F₁,k,rfl⟩ := List.mem_map.1 m
  exacts [h.scale F₁ k,h.dom F₁ k,h.emb F₁ k,h.law F₁ k]

theorem unit_prob (P : Params) (H : ℝ≥0∞) (R : Box → Record) (Fl : List FHG.Flag) :
    ((Fl.map unitFlag).map fun F => F.probR P H R).prod = (Fl.map fun F => F.probR P H R).prod := by
  rw [List.map_map]; rfl

/-- the largest flag is far below the period, uniformly in the parameters -/
theorem top_small [FHGR.U.Item3] {F : Fix3} (A : ℝ) (hA : 0 < A) :
    ∃ d0 : ℕ, ∀ d : ℕ, d0 ≤ d → ∀ q : Par, A*topR F q d ≤ (d:ℝ) := by
  obtain ⟨d0,h⟩ := log_pow_small one_pos F.M hA
  refine ⟨max d0 1,fun d hd q => ?_⟩
  have d1 : (1:ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
  unfold topR
  split_ifs with z
  · rw [mul_zero]; linarith
  have t := h d ((le_max_left _ _).trans hd)
  have u := FHGR.Rj_lt (F:=F) (q:=q) (d:=(d:ℝ)) (j:=Jd F q d-1) (by omega)
  rw [Real.rpow_neg (by linarith),Real.rpow_one] at t
  have v := mul_le_mul_of_nonneg_left u hA.le
  have w : A*Real.log (2+d)^F.M = (A*(d:ℝ)⁻¹*Real.log (2+d)^F.M)*d := by
    field_simp
  rw [w] at v
  nlinarith

theorem crude_late {P : Params} (s : 7*P.σ < 1) (s0 : 0 < P.σ) (C' : ℝ) :
    ∀ᶠ u : ℝ in atTop, Crude P C' u := by
  let o := FH.BP.overhead (boosted P).τ 49
  let A := 294*(3/2:ℝ)^(2+3*P.σ)
  filter_upwards [eventually_ge_atTop (1024:ℝ),
    eventually_ge_atTop (1202*FH.BP.speed (boosted P).τ),
    FH.small_pow (show 2+3*P.σ < 4 by linarith) A (show (0:ℝ) < 1/8 by norm_num),
    FH.small_pow (show (3:ℝ) < 4 by norm_num) (o*(3/2)^3) (show (0:ℝ) < 1/8 by norm_num),
    FH.small_pow (show 3+7*P.σ < 4 by linarith) C' (show (0:ℝ) < 1/8 by norm_num),
    FH.small_pow (show (2:ℝ) < 4 by norm_num) ((3/2)^2) (show (0:ℝ) < 1/8 by norm_num),
    FH.small_pow (show (0:ℝ) < 4 by norm_num) 25 (show (0:ℝ) < 1/8 by norm_num)]
    with u u0 u1 a₁ a₂ a₃ a₄ a₅
  refine ⟨by linarith,by linarith,?_⟩
  rw [Real.mul_rpow (by norm_num) (by linarith)]
  have p4 : u^(4:ℝ) = u^4 := by norm_cast
  have p3 : u^(3:ℝ) = u^3 := by norm_cast
  have p2 : u^(2:ℝ) = u^2 := by norm_cast
  rw [p4] at a₁ a₂ a₃ a₄ a₅
  rw [p3] at a₂
  rw [p2] at a₄
  rw [Real.rpow_zero] at a₅
  have q : 0 ≤ u^4 := by positivity
  change _ + o*_ + _ + _ + _ ≤ _
  have e₁ : 294*((3/2:ℝ)^(2+3*P.σ)*u^(2+3*P.σ)) = A*u^(2+3*P.σ) := by
    unfold A; ring
  have e₂ : o*(3/2*u)^3 = o*(3/2)^3*u^3 := by ring
  have e₃ : (3/2*u)^2 = (3/2)^2*u^2 := by ring
  rw [e₁,e₂,e₃]
  linarith

/-- the field from the screened bound on the torus -/
theorem top_of_screen [FHGR.U.Item3] (hB : P84B.Grain) (hD : D.Good) (hc : CstB6 Cf D cst t1)
    (cy : C10T rank M₀) (need : NeedScreen M₀) : TopStepS rank M₀ := by
  intro F hF hτ s₀ Clow C'
  obtain ⟨t₁,st⟩ := stage (b:=b) hD hc cy hF hτ Clow
  obtain ⟨t₂,sh⟩ := short_actual (b:=b) hD hc cy hF hτ Clow 12
  obtain ⟨t₃,sc⟩ := need F hF hτ Clow
  have σ1 : 7*F.X.P₀.σ < 1 := by
    obtain ⟨a,b,_,_,c,_⟩ := hF.x.g11
    linarith [hF.x.g12.2.2]
  obtain ⟨u₁,bud⟩ := eventually_atTop.1 (RiskF.budget_late hF.ok 0 0 (2*shield F.X.P₀+1000))
  obtain ⟨u₂,cr⟩ := eventually_atTop.1 (crude_late σ1 hF.x.g11.1 C')
  let t₄ : Thr := ⟨max (max u₁ u₂) (max s₀ (max 1024 (F.X.P₀.B:ℝ))),fun _ _ _ _ => 0,1,one_pos⟩
  refine ⟨(t₁.sup t₂).sup (t₃.sup t₄),fun Cy hy => ?_⟩
  obtain ⟨d₁,st⟩ := st Cy hy
  obtain ⟨d₂,sh⟩ := sh Cy hy
  obtain ⟨d₃,sc⟩ := sc Cy hy (500+baseCost F.X.P₀.τ+3)
  obtain ⟨d₄,_,sl⟩ := field_slack hF Cy
  have K₁ : (256:ℝ) ≤ F.X.P₀.K := by exact_mod_cast hF.x.kk.2.1
  obtain ⟨d₅,sm⟩ := top_small (F:=F) (8*F.X.P₀.K) (by linarith)
  refine ⟨max (max d₁ d₂) (max d₃ (max d₄ d₅)),
    fun q hq μ m d J g y hd ht hi hs hg hY hl loc => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄,h₅⟩ := hd
  rcases le_or_gt (d:ℝ) (12*q.Df) with small|big
  · exact sh q hq.left.right μ m d J g y h₂ ht hi hs hg hY hl small
  have S := st q hq.left.left μ m d J g y h₁ ht hi hs hg hY hl
  have N := sc q hq.right.left μ m d J g y h₃ ht hi hs hg hY hl
  have th := hq.right.right.Df.1
  change max (max u₁ u₂) (max s₀ (max 1024 (F.X.P₀.B:ℝ))) ≤ q.Df at th
  simp only [max_le_iff] at th
  obtain ⟨⟨v₁,v₂⟩,v₃,v₄,v₅⟩ := th
  have d0 : (0:ℝ) ≤ d := Nat.cast_nonneg _
  have rad : 2*q.Df ≤ q.r₀ := by
    refine le_trans ?_ ((Real.add_one_le_exp _).trans hq.r)
    have : q.Df ≤ q.Λ := (le_self_pow₀ hq.Df.2 (by decide)).trans hq.Λ
    nlinarith
  have rm := sm d h₅ q
  have T0 : 0 ≤ topR F q d := by
    unfold topR; split_ifs
    · exact le_rfl
    · exact (Rj_pos hF.ok (R0_pos hq) _).le
  have rm' : 8*topR F q d ≤ d := by nlinarith
  intro G Fl hG hFl
  obtain ⟨c,eP,eH,eg,ey,eΦ,ed,eJ,eF,ec,eE,ech,et⟩ := start hG (unit_ok hFl) (by linarith) rm' ht.2.2.1
    (prm M₀ F q μ m) (Hof g) g y ((M₀).pref F q μ (Jd F q d) y g) (q.Λ+1-3*|y.vec 2|)
    (-((q.Λ+1)*G.E) + load (Fl.map unitFlag))
  have w : Arena.World c M₀ F q μ m g (Jd F q d) y d J q.ε₀ 0 0 (topR F q d) (3/2*q.Df) ((d:ℝ)/8) := {
    adm := hF, eP := eP, eH := eH, eg := eg, ey := ey, eΦ := eΦ, ed := ed, eJ := eJ
    cost := by rw [ec,eF,Arena.owed,eE]
    charge := ech
    flags := by rw [ed,eJ,eF]; exact unit_ok hFl
    unit := by
      rw [eF]; intro F m
      obtain ⟨F,_,rfl⟩ := List.mem_map.1 m
      rfl
    even := ed ▸ ht.1
    rate := S.ready.pin.le
    loose := by rw [eΦ]; exact prefix_loose _ _ _
    pot := by rw [eΦ]; exact model_soft S.ready.weak
    meas := by rw [eΦ]; exact S.ready.weak.meas
    eB := by
      have := hB F hF
      exact_mod_cast (show (1024:ℝ) ≤ F.X.P₀.B by linarith)
    r₀ := by linarith
    rm := by rw [ed]; exact rm'
    lo := le_rfl
    hi := by rw [ed]; linarith
    per := by rw [ed,eJ]; exact ht.2.2.1
    slack := fun u a e => sl d h₄ y hY u (by linarith) (by linarith)
    cash := fun u a _ => bud u (by linarith) }
  have locs : ∀ u, 3/2*q.Df ≤ u → u ≤ (d:ℝ)/8 →
      Loc7 actual M₀ F q Clow C' μ m (Jd F q d) y g u := fun u a e =>
    loc u (by linarith) (by linarith)
  have DR : 3/2*q.Df ≤ (d:ℝ)/8 := by linarith
  have cash : Crude (prm M₀ F q μ m) C' q.Df := by
    have z := cr q.Df v₂
    exact ⟨z.low,z.rate,z.pay⟩
  have fin := Arena.world_all locs (by linarith) (by linarith) DR (by linarith)
    (by nlinarith) (by linarith) rfl S.range N
    (Arena.final_cut (J:=J) (rm:=topR F q d) rfl (locs _ le_rfl DR) cash DR hq.Λ
      S.range.μ S.range.ν S.range.field S.ready.ε S.ready.pin S.range.high) c w
  rw [et,eP,eg,ey,eΦ,ed,eJ] at fin
  simp only [unit_prob] at fin
  have e₁ : load (Fl.map unitFlag) = (Fl.map fun F => F.r^(3/2:ℝ)).sum := by
    unfold load; rw [List.map_map]; rfl
  rw [e₁] at fin
  have k := mul_le_mul_left' fin
    (expW ((q.Λ+1)*G.E - 1*(Fl.map fun F => F.r^(3/2:ℝ)).sum))
  rw [← mul_assoc,FH.P84R.expW_add] at k
  have z : (q.Λ+1)*G.E - 1*(Fl.map fun F => F.r^(3/2:ℝ)).sum +
      (-((q.Λ+1)*G.E) + (Fl.map fun F => F.r^(3/2:ℝ)).sum) = 0 := by ring
  rw [z,FH.P84R.expW_zero,one_mul] at k
  exact k

/-- **the field `top` of `Assertions8`**, for the constants of the closing theorem -/
theorem top {T : FH.R5.Tl} (hT : T.Ok) (hD : D.Good)
    (hc : @CstB6 (FH.R5.item3 T) Cf D cst t1)
    (cz : @C10T (FH.R5.item3 T) (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) M₀) :
    @TopStepS (FH.R5.item3 T) (FH.T.pull (FH.W.rkF (FH.K.rkK FH.b₀))) (modelP D (prefB D b cst)) :=
  letI := FH.R5.item3 T
  top_of_screen (P84B.grain hT) hD hc cz (P84B.need_screen hT hD hc cz)

#print axioms top_of_screen
#print axioms top
end P84T
