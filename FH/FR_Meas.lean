/-
FH.FR_Meas: means over history and placement for the citations of F.17–F.22: additivity, constants, measurability. No axioms, no `sorry`.
-/
import FH.FR_Stmt2
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-- `φ` (a function of history and box) is measurable in the event times, the side and the shift of the candidate -/
def JM (φ : MHist → Box → ℝ≥0∞) : Prop := ∀ Q lam G (k : ℕ) (ev : Fin k → FreeEvent) ph x,
  Measurable fun z : (Fin k → ℝ) × ℝ × V3 => φ ⟨Q, lam, G, ⟨k, z.1, ev⟩, false⟩ (cand ph x z.2.1 z.2.2)

theorem meas_cube (κ : ℝ) : MeasurableSet {z : ℝ × V3 | z.2 ∈ cubeS κ z.1} := by
  have e : {z : ℝ × V3 | z.2 ∈ cubeS κ z.1} = {z | -(κ * z.1) ≤ z.2.1 ∧ z.2.1 ≤ κ * z.1 ∧ -(κ * z.1) ≤ z.2.2.1 ∧ z.2.2.1 ≤ κ * z.1 ∧
      -(κ * z.1) ≤ z.2.2.2 ∧ z.2.2.2 ≤ κ * z.1} := by
    ext z; simp only [cubeS, Set.mem_setOf_eq, Set.mem_prod, Set.mem_Icc]; tauto
  rw [e]
  have m1 : Measurable fun z : ℝ × V3 => -(κ * z.1) := by fun_prop
  have m2 : Measurable fun z : ℝ × V3 => κ * z.1 := by fun_prop
  have a1 : Measurable fun z : ℝ × V3 => z.2.1 := by fun_prop
  have a2 : Measurable fun z : ℝ × V3 => z.2.2.1 := by fun_prop
  have a3 : Measurable fun z : ℝ × V3 => z.2.2.2 := by fun_prop
  exact (measurableSet_le m1 a1).inter ((measurableSet_le a1 m2).inter ((measurableSet_le m1 a2).inter ((measurableSet_le a2 m2).inter
    ((measurableSet_le m1 a3).inter (measurableSet_le a3 m2)))))
theorem meas_cube1 (κ u : ℝ) : MeasurableSet (cubeS κ u) := by
  unfold cubeS; exact measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)

/-- the inner mean is measurable in the parameters -/
theorem placeE_meas {α : Type} [MeasurableSpace α] (κ : ℝ) {f : α × ℝ × V3 → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun z : α × ℝ => placeE κ z.2 fun v => f (z.1, z.2, v) := by
  have key : ∀ g : α × ℝ × V3 → ℝ≥0∞, Measurable g → Measurable fun z : α × ℝ => ∫⁻ v in cubeS κ z.2, g (z.1, z.2, v) := by
    intro g hg
    have e : (fun z : α × ℝ => ∫⁻ v in cubeS κ z.2, g (z.1, z.2, v)) =
        fun z => ∫⁻ v, ({y : ℝ × V3 | y.2 ∈ cubeS κ y.1}.indicator (fun y => g (z.1, y))) (z.2, v) := by
      funext z
      rw [← lintegral_indicator (meas_cube1 κ z.2)]
      rfl
    rw [e]
    refine Measurable.lintegral_prod_right' (f := fun p : (α × ℝ) × V3 => ({y : ℝ × V3 | y.2 ∈ cubeS κ y.1}.indicator (fun y => g (p.1.1, y))) (p.1.2, p.2)) ?_
    have : (fun p : (α × ℝ) × V3 => ({y : ℝ × V3 | y.2 ∈ cubeS κ y.1}.indicator (fun y => g (p.1.1, y))) (p.1.2, p.2)) =
        ({p : (α × ℝ) × V3 | p.2 ∈ cubeS κ p.1.2}).indicator fun p => g (p.1.1, p.1.2, p.2) := by
      funext p; rfl
    rw [this]
    refine Measurable.indicator (hg.comp (by fun_prop)) ?_
    exact (meas_cube κ).preimage (f := fun p : (α × ℝ) × V3 => (p.1.2, p.2)) (by fun_prop)
  have hv : Measurable fun z : α × ℝ => volume (cubeS κ z.2) := by
    have := key (fun _ => 1) measurable_const
    simpa using this
  exact hv.inv.mul (key f hf)

/-- mean over side and shift, for a general function -/
def sideE (rnd : Bool) (r κ : ℝ) (F : ℝ × V3 → ℝ≥0∞) : ℝ≥0∞ :=
  if rnd then (er r)⁻¹ * ∫⁻ u in Set.Icc r (2 * r), placeE κ u fun v => F (u, v) else placeE κ r fun v => F (r, v)
theorem sideE_meas {α : Type} [MeasurableSpace α] (rnd : Bool) (r κ : ℝ) {f : α × ℝ × V3 → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun a : α => sideE rnd r κ fun z => f (a, z) := by
  have hm := placeE_meas κ hf
  generalize hg : (fun z : α × ℝ => placeE κ z.2 fun v => f (z.1, z.2, v)) = g at hm
  have hg' : ∀ a u, placeE κ u (fun v => f (a, u, v)) = g (a, u) := fun a u => by rw [← hg]
  simp only [sideE, hg']
  cases rnd
  · simp only [Bool.false_eq_true, if_false]
    exact hm.comp (by fun_prop : Measurable fun a : α => (a, r))
  · simp only [if_true]
    exact Measurable.const_mul (Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Icc r (2 * r))) hm) _
theorem placeE_add (κ u : ℝ) {F : V3 → ℝ≥0∞} (G : V3 → ℝ≥0∞) (hF : Measurable F) : placeE κ u (fun v => F v + G v) = placeE κ u F + placeE κ u G := by
  unfold placeE; rw [lintegral_add_left hF, mul_add]
theorem sideE_add (rnd : Bool) (r κ : ℝ) {F : ℝ × V3 → ℝ≥0∞} (G : ℝ × V3 → ℝ≥0∞) (hF : Measurable F) :
    sideE rnd r κ (fun z => F z + G z) = sideE rnd r κ F + sideE rnd r κ G := by
  have h1 : ∀ u : ℝ, Measurable fun v : V3 => F (u, v) := fun u => hF.comp (by fun_prop)
  unfold sideE
  cases rnd
  · exact placeE_add κ r _ (h1 r)
  · simp only [if_true]
    rw [← mul_add]; congr 1
    simp only [fun u => placeE_add κ u (fun v => G (u, v)) (h1 u)]
    refine lintegral_add_left ?_ _
    have h2 := placeE_meas (α := Unit) κ (f := fun z => F z.2) (hF.comp measurable_snd)
    generalize hg : (fun z : Unit × ℝ => placeE κ z.2 fun v => F (z.2, v)) = g at h2
    have hg' : ∀ u, placeE κ u (fun v => F (u, v)) = g ((), u) := fun u => by rw [← hg]
    simp only [hg']
    exact h2.comp (by fun_prop : Measurable fun u : ℝ => ((), u))
theorem avg_side (r : Cnd) (f : Box → ℝ≥0∞) : r.avg f = ∑' ph, r.law ph * sideE r.rnd r.r r.κ fun z => f (cand ph r.x z.1 z.2) := rfl

theorem avg_meas (r : Cnd) {φ : MHist → Box → ℝ≥0∞} (h : JM φ) (Q lam G) (k : ℕ) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => r.avg (φ ⟨Q, lam, G, ⟨k, ts, ev⟩, false⟩) := by
  haveI : Countable Phase := by
    have : Function.Injective fun p : Phase => (p.o, p.up1, p.up2, p.rev) := by
      rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ hh; simp only [Prod.mk.injEq] at hh; obtain ⟨rfl, rfl, rfl, rfl⟩ := hh; rfl
    exact this.countable
  simp only [avg_side]
  refine Measurable.ennreal_tsum fun ph => Measurable.const_mul ?_ _
  exact sideE_meas r.rnd r.r r.κ (h Q lam G k ev ph r.x)

theorem avg_mono (r : Cnd) {f g : Box → ℝ≥0∞} (h : ∀ Q', f Q' ≤ g Q') : r.avg f ≤ r.avg g := by
  unfold Cnd.avg placeE
  refine ENNReal.tsum_le_tsum fun ph => mul_le_mul_left' ?_ _
  split
  · exact mul_le_mul_left' (lintegral_mono fun u => mul_le_mul_left' (lintegral_mono fun v => h _) _) _
  · exact mul_le_mul_left' (lintegral_mono fun v => h _) _
theorem avg_add (r : Cnd) {φ : MHist → Box → ℝ≥0∞} (h : JM φ) (Q lam G) (fl : FreeList) (g : Box → ℝ≥0∞) :
    r.avg (fun Q' => φ ⟨Q, lam, G, fl, false⟩ Q' + g Q') = r.avg (φ ⟨Q, lam, G, fl, false⟩) + r.avg g := by
  obtain ⟨k, ts, ev⟩ := fl
  have hm := fun ph => (h Q lam G k ev ph r.x).comp (by fun_prop : Measurable fun z : ℝ × V3 => (ts, z))
  simp only [avg_side]
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun ph => ?_
  rw [← mul_add]; congr 1
  exact sideE_add r.rnd r.r r.κ (fun z => g (cand ph r.x z.1 z.2)) (hm ph)
theorem placeE_const {κ u : ℝ} (h : 0 < κ * u) (a : ℝ≥0∞) : placeE κ u (fun _ => a) = a := by
  unfold placeE
  rw [lintegral_const, Measure.restrict_apply_univ]
  have hv : volume (cubeS κ u) = er (2 * (κ * u)) * (er (2 * (κ * u)) * er (2 * (κ * u))) := by
    unfold cubeS; rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [show κ * u - -(κ * u) = 2 * (κ * u) by ring]
  have h0 : er (2 * (κ * u)) ≠ 0 := by simpa using h
  have h1 : er (2 * (κ * u)) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [hv, mul_comm, mul_assoc, ENNReal.mul_inv_cancel (mul_ne_zero h0 (mul_ne_zero h0 h0)) (ENNReal.mul_ne_top h1 (ENNReal.mul_ne_top h1 h1)), mul_one]
theorem avg_const (r : Cnd) (hr : 0 < r.r) (hκ : 0 < r.κ) (hl : ∑' ph, r.law ph = 1) (a : ℝ≥0∞) : r.avg (fun _ => a) = a := by
  have e : sideE r.rnd r.r r.κ (fun _ => a) = a := by
    unfold sideE
    split
    · rw [setLIntegral_congr_fun measurableSet_Icc (g := fun _ => a) fun u hu => placeE_const (mul_pos hκ (lt_of_lt_of_le hr hu.1)) a,
        lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc, show 2 * r.r - r.r = r.r by ring, mul_comm, mul_assoc,
        ENNReal.mul_inv_cancel (by simpa using hr) ENNReal.ofReal_ne_top, mul_one]
    · exact placeE_const (mul_pos hκ hr) a
  simp only [avg_side, e]
  rw [ENNReal.tsum_mul_right, hl, one_mul]

/-! ## The named measurability hypothesis -/
open Classical in
/-- trace sum of test 5 on regular sides, `0` on screened ones -/
def trR (rk : RankRule) (c : Case) (t : ℝ) (h : MHist) (Q' : Box) : ℝ≥0∞ := if Screened c.P c.H Q'.s then 0 else er (trace rk c t h Q')
open Classical in
/-- NAMED ASSUMPTION (measurability, not discussed in the text): admission, the tests except 5 and the trace sum are measurable in event times, side
and shift (the trace sum also for each level), and the weight of a history is measurable in the event times. It is a condition on the rank rule `rk`: an arbitrary rule could be
non-measurable in the time of the cube. For the rule of B.D3 these are finite combinations of Borel functions. -/
structure MeasOk (rk : RankRule) : Prop where
  adm : ∀ P H, JM fun h Q' => if Admitted P H Q' (candRec rk h Q') then 1 else 0
  no5 : ∀ P H, JM fun h Q' => if ¬ Excl Q' ∧ ¬ PassNo5 P H Q' (candRec rk h Q') then 1 else 0
  tr : ∀ (c : Case) (t : ℝ), JM (trR rk c t)
  lev : ∀ (c : Case) (j : ℕ), JM fun h Q' => er (∑ T ∈ tilesAt j, (Q'.s / 2 ^ j) ^ 3 * hfun (|Fc rk c.P h Q' T| / (Q'.s / 2 ^ j) ^ 2))
  wt : ∀ (c : Case) (w : Wit), PotOkM c.P.ε₀ c.Φ → ∀ k (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ =>
    weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) ts ev

theorem padm_meas (hm : MeasOk rk) (P H) (F : Flag) (Q lam G) (k : ℕ) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => F.padm rk P H ⟨Q, lam, G, ⟨k, ts, ev⟩, false⟩ := avg_meas F.cnd (hm.adm P H) Q lam G k ev
theorem prob_meas (hm : MeasOk rk) (P H) (F : Flag) (Q lam G) (k : ℕ) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => F.prob rk P H ⟨Q, lam, G, ⟨k, ts, ev⟩, false⟩ := by
  have h := padm_meas hm P H F Q lam G k ev
  unfold Flag.prob
  cases F.mode <;> simp only
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const measurable_const
  · exact (measurable_const.sub h).pow_const _
  · exact Measurable.ite (measurableSet_lt h measurable_const) measurable_const ((measurable_const.sub h).pow_const _)

/-! ## Mass and mean -/
def FM (f : FreeList → ℝ≥0∞) : Prop := ∀ k (ev : Fin k → FreeEvent), Measurable fun ts : Fin k → ℝ => f ⟨k, ts, ev⟩
theorem mass_mono (c : Case) (w : Wit) {f g : FreeList → ℝ≥0∞} (h : ∀ fl, f fl ≤ g fl) : w.mass rk c f ≤ w.mass rk c g := by
  unfold Wit.mass Zw ZG kernelF
  refine mul_le_mul_left' (mul_le_mul_left' (ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun ev => lintegral_mono fun ts => ?_) _) _
  exact mul_le_mul_left' (mul_le_mul_left' (mul_le_mul_left' (h _) _) _) _
theorem mass_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) {f g : FreeList → ℝ≥0∞} (hf : FM f) :
    w.mass rk c (fun fl => f fl + g fl) = w.mass rk c f + w.mass rk c g := by
  unfold Wit.mass Zw ZG kernelF
  rw [← mul_add, ← mul_add, ← ENNReal.tsum_add]
  congr 2
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun ev => ?_
  rw [← lintegral_add_left]
  · refine lintegral_congr fun ts => ?_
    ring
  · have hp : Measurable fun ts : Fin k → ℝ => (w.Fl.map fun F => F.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, ts, ev⟩, false⟩).prod := by
      induction w.Fl with
      | nil => simp
      | cons F L ih => simp only [List.map_cons, List.prod_cons]; exact (prob_meas hm _ _ F _ _ _ k ev).mul ih
    exact (hm.wt c w hΦ k ev).mul (hp.mul ((he k ev).mul (hf k ev)))
theorem mass_const (c : Case) (w : Wit) {a : ℝ≥0∞} (ha : a ≠ ⊤) : w.mass rk c (fun _ => a) = a * w.mass rk c fun _ => 1 := by
  unfold Wit.mass Zw ZG
  rw [mul_left_comm a, mul_left_comm a]; congr 2
  unfold kernelF
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ha]; exact lintegral_congr fun ts => by ring
theorem E_const (c : Case) (w : Wit) (h0 : w.mass rk c (fun _ => 1) ≠ 0) (h1 : w.mass rk c (fun _ => 1) ≠ ⊤) {a : ℝ≥0∞} (ha : a ≠ ⊤) :
    w.E rk c (fun _ => a) = a := by
  unfold Wit.E; rw [mass_const c w ha, mul_div_assoc, ENNReal.div_self h0 h1, mul_one]
theorem E_mono (c : Case) (w : Wit) {f g : FreeList → ℝ≥0∞} (h : ∀ fl, f fl ≤ g fl) : w.E rk c f ≤ w.E rk c g :=
  ENNReal.div_le_div_right (mass_mono c w h) _
theorem E_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) {f g : FreeList → ℝ≥0∞} (hf : FM f) :
    w.E rk c (fun fl => f fl + g fl) = w.E rk c f + w.E rk c g := by
  unfold Wit.E; rw [mass_add hm c w hΦ he hf, ENNReal.add_div]
theorem EC_FM {φ : MHist → Box → ℝ≥0∞} (h : JM φ) (w : Wit) (r : Cnd) : FM fun fl => r.avg fun Q' => φ (w.h fl) Q' :=
  fun k ev => avg_meas r h _ _ _ k ev
theorem EC_add (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (r : Cnd) {φ ψ : MHist → Box → ℝ≥0∞} (h : JM φ) :
    w.EC rk c r (fun h Q' => φ h Q' + ψ h Q') = w.EC rk c r φ + w.EC rk c r ψ := by
  unfold Wit.EC
  rw [← E_add hm c w hΦ he (EC_FM h w r)]
  congr 1; funext fl
  exact avg_add r h _ _ _ fl _
theorem EC_mono (c : Case) (w : Wit) (r : Cnd) {φ ψ : MHist → Box → ℝ≥0∞} (h : ∀ fl Q', φ (w.h fl) Q' ≤ ψ (w.h fl) Q') : w.EC rk c r φ ≤ w.EC rk c r ψ :=
  E_mono c w fun fl => avg_mono r (h fl)

/-! ## Exchange of the side with the history -/
instance : Countable FreeEvent := by
  let f : FreeEvent → (Site × Bool × Letter × Letter × Letter × Letter) ⊕ (Site × Letter × Letter) := fun
    | .move x h a b a' b' => .inl (x, h, a, b, a', b')
    | .pin x a a' => .inr (x, a, a')
  have : Function.Injective f := by
    intro p q h; cases p <;> cases q <;> simp_all [f]
  exact this.countable
theorem mass_swap (hm : MeasOk rk) (c : Case) (w : Wit) (hΦ : PotOkM c.P.ε₀ c.Φ) (he : FM w.ev) (S : Set ℝ) {F : ℝ → FreeList → ℝ≥0∞}
    (hF : ∀ k (ev : Fin k → FreeEvent), Measurable fun z : (Fin k → ℝ) × ℝ => F z.2 ⟨k, z.1, ev⟩) :
    w.mass rk c (fun fl => ∫⁻ u in S, F u fl) = ∫⁻ u in S, w.mass rk c (F u) := by
  have hW : ∀ k (ev : Fin k → FreeEvent), Measurable fun z : (Fin k → ℝ) × ℝ =>
      weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) z.1 ev *
        ((w.Fl.map fun G => G.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, z.1, ev⟩, false⟩).prod * (w.ev ⟨k, z.1, ev⟩ * F z.2 ⟨k, z.1, ev⟩)) := by
    intro k ev
    have hp : Measurable fun ts : Fin k → ℝ => (w.Fl.map fun F => F.prob rk c.P c.H ⟨w.Q, w.wall, w.G, ⟨k, ts, ev⟩, false⟩).prod := by
      induction w.Fl with
      | nil => simp
      | cons F L ih => simp only [List.map_cons, List.prod_cons]; exact (prob_meas hm _ _ F _ _ _ k ev).mul ih
    exact ((hm.wt c w hΦ k ev).comp measurable_fst).mul ((hp.comp measurable_fst).mul (((he k ev).comp measurable_fst).mul (hF k ev)))
  unfold Wit.mass Zw ZG kernelF
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  congr 2
  rw [lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [lintegral_tsum]
    · refine tsum_congr fun ev => ?_
      rw [← lintegral_lintegral_swap (hW k ev).aemeasurable]
      refine lintegral_congr fun ts => ?_
      have h1 : Measurable fun u : ℝ => F u ⟨k, ts, ev⟩ := (hF k ev).comp (by fun_prop : Measurable fun u : ℝ => (ts, u))
      simp only [← mul_assoc]
      rw [lintegral_const_mul _ h1]
    · intro ev; exact (Measurable.lintegral_prod_left' (hW k ev)).aemeasurable
  · intro k; exact (Measurable.ennreal_tsum fun ev => Measurable.lintegral_prod_left' (hW k ev)).aemeasurable

#print axioms mass_swap
#print axioms EC_add
#print axioms avg_const
#print axioms prob_meas
end FH
