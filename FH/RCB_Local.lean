import FH.RF_All
import FH.SY_MeasR
import FH.W_LC

/-
Positive-rate locality. Only support, incidence and measurability are used. There is no assumption about pin-free supports at positive rate.
-/



open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open Classical
structure Shape (Φ : MPot) : Prop where
  reads : ∀ X h h' m m', AgreeOn X h h' →
    m.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) = m'.filter (fun p => decide ((p.1, ⌊p.2⌋) ∈ X)) →
    Φ X h m = Φ X h' m'
  meas : FH.K.PMeas Φ
  empty : ∀ h mk, Φ ∅ h mk = 0
  conn : ∀ X, ¬ FH.B.Conn X → ∀ h mk, Φ X h mk = 0

structure Weak (ε₀ : ℝ) (Φ : MPot) : Prop extends Shape Φ where
  norm : ∃ β : Finset Cell → ℝ, (∀ X h m, |Φ X h m| ≤ β X) ∧
    ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) →
      ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε₀
  small : ε₀ ≤ 1

theorem weak_of {ε : ℝ} {Φ : MPot} (h : FH.U.PotOkM ε Φ) : Weak ε Φ :=
  ⟨⟨h.reads,h.meas,h.empty,h.conn⟩,h.norm,h.small⟩

section
open FHGR.U.W FHGR.U FHG
open FH.HI FH.PA FH.P FH.R6
variable [FHGR.U.Item3]
def Shapes (M : FHG.Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ →
  ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m D g : ℝ, 1 ≤ D →
  InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
  (∀ X h mk,M.pref F q μ 0 FHG.Fld.zero g X h mk = 0) ∧
  ∀ J, FH.RiskC.Shape (M.pref F q μ J FHG.Fld.zero g)

theorem shapes {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} 
    {t1 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) : Shapes (modelP D (prefB D b cst)) := by
  obtain ⟨t, hm⟩ := FH.SY.prefB_meas hD (b := b) h1
  obtain ⟨t', hc⟩ := FH.SY.supp_range h1 b
  intro F hF hτ
  refine ⟨(t F).sup (t' F),fun q hq μ m S g hS hi hs g0 g1 => ?_⟩
  have hsm : FHG.Sub (modelP0 D) q.ε μ (mP D q.ε μ) := by
    have i : m = mP D q.ε μ := hs.2
    rw [← i]; exact hs
  refine ⟨fun X h mk => prefB_zero _ _ X h mk,fun J => ?_⟩
  exact ⟨prefB_reads _ _ _,
    hm F hF hτ q hq.left μ _ S g hS hi hsm g0 g1 J _,
    fun h mk => (hc F hF hτ q hq.right μ _ J _ g mk).1 h,
    fun X hX w mk => (hc F hF hτ q hq.right μ _ J _ g mk).2 X hX w⟩
end
#print axioms weak_of
#print axioms shapes
end FH.RiskC
end

/-
Incidence control for every real pin rate in the unit interval via the C.17 stage estimates. Adapted from FH.W_C10.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FHGR.U.W FHGR.U FHG
open Classical
variable [FHGR.U.Item3] {rk : FHG.RankRule} {M : FHG.Model}
theorem weak_stage (h : C10zS rk M) (hs : Shapes M) : ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (J : ℕ) (g : ℝ), 1 ≤ D →
  InI M F q D μ → FHG.Sub M q.ε μ m → 0 ≤ g → g ≤ 1 → (∀ i < J, FHGR.U.LC rk M F q μ m i g (q.Λ + 1) 1 Clow) → Weak q.ε₀ (M.pref F q μ J Fld.zero g) := by
  intro Cl hCl F hF hτ
  obtain ⟨C, t1, h⟩ := h Cl hCl F hF hτ
  obtain ⟨t2, hs⟩ := hs F hF hτ
  obtain ⟨x0, x1, hx⟩ := stage_term (C := C) hF.ok.s.1
  have hρ := hF.ok.s.2.1
  set G := (1 - F.rh⁻¹)⁻¹ with hG
  have ρi : F.rh⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have ρ0 : 0 < F.rh⁻¹ := inv_pos.2 (by linarith)
  have G0 : 0 < G := inv_pos.2 (by linarith)
  refine ⟨(t1.sup t2).sup ⟨0, fun _ _ _ e => max x0 (G / e), 1, one_pos⟩, fun q hq μ m D J g hD hμ hsub g0 g1 hl => ?_⟩
  obtain ⟨z0, hsh⟩ := hs q hq.left.right μ m D g hD hμ hsub g0 g1
  have sh := hsh J
  have R := hq.right.R.2
  simp only [max_le_iff] at R
  have R0 := R0_pos hq
  have e0 := hq.e0.1
  -- the bounds of the stages
  have hb : ∀ i, ∃ β : Finset Cell → ℝ, i < J → (∀ X h mk, |M.pref F q μ (i + 1) Fld.zero g X h mk - M.pref F q μ i Fld.zero g X h mk| ≤ β X) ∧
      ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ (Rj F q i)⁻¹ := by
    intro i
    by_cases hi : i < J
    · obtain ⟨β, b1, b2⟩ := h q hq.left.left μ m D i g hD hμ hsub g0 g1 fun k hk => hl k (by omega)
      refine ⟨β, fun _ => ⟨b1, fun z S hS => (b2 z S hS).trans ?_⟩⟩
      have r := FHGR.Rj_ge hF.ok R0.le i
      have r0 := Rj_pos hF.ok R0 i
      calc _ ≤ |C| * Rj F q i ^ (15 : ℝ) * Real.exp (-(Rj F q i ^ F.νt)) := by gcongr; exact le_abs_self _
        _ ≤ _ := hx _ (R.1.trans r)
        _ ≤ 1 * (Rj F q i)⁻¹ := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.2 (by have : 0 ≤ Rj F q i ^ F.νt := by positivity
                                                                                      linarith)) (by positivity)
        _ = _ := one_mul _
    · exact ⟨0, fun h => absurd h hi⟩
  choose β hβ using hb
  have tel : ∀ n ≤ J, ∀ X h mk, |M.pref F q μ n Fld.zero g X h mk| ≤ ∑ i ∈ Finset.range n, β i X := by
    intro n
    induction n with
    | zero => intro _ X h mk; rw [z0]; simp
    | succ n ih =>
      intro hn X h mk
      rw [Finset.sum_range_succ]
      have a := (hβ n (by omega)).1 X h mk
      have b := ih (by omega) X h mk
      have := abs_add_le (M.pref F q μ n Fld.zero g X h mk) (M.pref F q μ (n + 1) Fld.zero g X h mk - M.pref F q μ n Fld.zero g X h mk)
      rw [add_sub_cancel] at this
      linarith
  refine ⟨sh,⟨fun X => ∑ i ∈ Finset.range J, β i X, fun X h mk => tel J le_rfl X h mk, fun z S hS => ?_⟩,?_⟩
  · calc ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * ∑ i ∈ Finset.range J, β i X = ∑ i ∈ Finset.range J, ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β i X := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun X _ => Finset.mul_sum _ _ _
      _ ≤ ∑ i ∈ Finset.range J, (Rj F q i)⁻¹ := Finset.sum_le_sum fun i hi => (hβ i (Finset.mem_range.1 hi)).2 z S hS
      _ = q.R₀⁻¹ * ∑ i ∈ Finset.range J, F.rh⁻¹ ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by unfold Rj; rw [mul_inv, inv_pow]
      _ ≤ q.R₀⁻¹ * G := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [hG, ← tsum_geometric_of_lt_one ρ0.le ρi]
          exact (summable_geometric_of_lt_one ρ0.le ρi).sum_le_tsum _ fun _ _ => by positivity
      _ ≤ q.ε₀ := by
          have := R.2; rw [div_le_iff₀ e0] at this
          rw [inv_mul_le_iff₀ R0]; linarith
  · exact hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))


#print axioms weak_stage
end FH.RiskC
end

/-
Zero-field terminal estimate adapted from FH.U_B8 and FH.RF_Bound. The current centering drops out identically and the slope remains in the history.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {Q : Box} {G : Graph} {c : Case} {Cs L : ℝ}
theorem weak_bound {ε : ℝ} {Φ : MPot} (hΦ : Weak ε Φ) (h0 : 0 ≤ ε) {Q : Box} (hl : 1 ≤ Q.len) (ext : ExtM) (m : Marks) (h : History) :
    |PhiOnM Φ Q ext m h| ≤ ε * (3 * Q.vol) := by
  classical
  haveI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (BR.cells_card hl) h0)
  obtain ⟨β, n1, n2⟩ := hΦ.norm
  cases ext with
  | open_ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X h m) (fun X => n1 X h m) n2 (BR.cellsOf Q) Q.inside fun X hX h0 => BR.inside_cell hX fun hh => h0 (by rw [hh]; exact hΦ.empty _ _)).2
  | cond h₀ m₀ =>
    exact (FHGR.U.inc_sum (v := fun X => Φ X (merge h₀ h) (m₀ ++ m)) (fun X => n1 X _ _) n2 (BR.cellsOf Q) Q.meets fun X hX _ => BR.meets_cell hX).2

theorem estimate {P : Params} {Cμ : ℝ} (hS : B.Stand Cμ {P with ν := 1}) {g : ℝ} (hg : 0 ≤ g) (hb : n3 0 ≤ 1) {Φ : MPot} (hΦ : Weak P.ε₀ Φ) {Q : Box} (hl : 1 ≤ Q.len)
    (ext : ExtM) (lam : Record) (G : Graph) {L : ℝ} (hL : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight P g 0 (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0 → g ^ (B.nPin ev + nSrc Q G) ≤ Real.exp (-L)) {f : FreeList → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    ZG P g 0 Φ ext Q lam G f ≤ er (Real.exp (BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => 0) - L + 1056 * P.τ * Q.vol)) := by
  unfold ZG
  have k := BR.kernelF_le (P := P) (g := g) (Ψ := PhiOnM Φ Q ext G.marks) (Q := Q) (w := lam.wlo) (w' := lam.whi) (pres := presG Q lam G) (f := f) hb
    (c := er (g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => 0))) (A := BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => 0) - L) ENNReal.ofReal_ne_top ?_
  · refine le_trans k ?_
    calc _ ≤ er (Real.exp (BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => 0) - L + 1056 * P.τ * Q.vol)) * 1 := mul_le_mul_left' (BR.EPi_le_one P 0 Q hf) _
      _ = _ := mul_one _
  intro n ts ev
  by_cases hw : weight P g 0 (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev = 0
  · rw [hw, mul_zero]; exact zero_le _
  have h1 := BR.weight_leF hS hg hb (weak_bound hΦ hS.1 hl ext G.marks) lam.wlo lam.whi (presG Q lam G) ts ev
  have hw' : weight P g 0 (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev =
      weight {P with ν := 1} g 0 (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev := by
    simp only [weight,Pi.zero_apply,zero_mul,Finset.sum_const_zero]
    rfl
  rw [show B.okRate {P with ν:=1} 0 Q = B.okRate P 0 Q from rfl,
    show BR.cV {P with ν:=1} Cμ = BR.cV P Cμ from rfl] at h1
  rw [hw']
  refine (mul_le_mul_left' h1 _).trans ?_
  have p0 : 0 ≤ ∏ i, B.okRate P 0 Q (ev i) := Finset.prod_nonneg fun i _ => BR.okRate_nonneg _ _ _ _
  simp only [er]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hL n ts ev hw
  rw [pow_add] at this
  calc _ = (∏ i, B.okRate P 0 Q (ev i)) * ((g ^ B.nPin ev * g ^ nSrc Q G) * (Real.exp (edgeX Q 1 G fun _ => 0) * Real.exp (BR.cV P Cμ * Q.vol))) := by ring
    _ ≤ (∏ i, B.okRate P 0 Q (ev i)) * (Real.exp (-L) * (Real.exp (edgeX Q 1 G fun _ => 0) * Real.exp (BR.cV P Cμ * Q.vol))) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem edge_price (hG : GraphOk Q G) (hb : n3 0 ≤ 1)
    (hp : ∀ e, Full Q G e → 24 ≤ (G.edge e).charge)
    (h : ∃ e, Full Q G e ∧ c.Λ-1 ≤ (G.edge e).charge)
    (hst : FH.B.Stand Cs {c.P with ν := 1}) (pot : Weak c.P.ε₀ c.Φ) (hl : 1 ≤ Q.len)
    (rk : RankRule) (lam : Record) (E : ExtM)
    (hL : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight c.P c.g 0 (PhiOnM c.Φ Q E G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0 →
      c.g ^ (FH.B.nPin ev + nSrc Q G) ≤ Real.exp (-L)) :
    upper (Zw rk c.P c.g 0 c.Φ E Q lam G c.H [] fun _ => 1)
      ((cV c.P Cs + 1056*c.P.τ)*Q.vol + 25 - c.Λ - L) := by
  classical
  have m := estimate hst (g_nonneg c) hb pot hl E lam G hL
    (f:=fun _ => 1) (fun _ => le_rfl)
  have l := one_edge hG hb hp h
  unfold Zw
  simp only [List.map_nil,List.sum_nil,List.prod_nil,add_zero,one_mul]
  apply FH.K.up_iff.mpr
  refine (mul_le_mul_left' m _).trans ?_
  rw [er_exp]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  unfold charges aggregate at l
  linarith only [l]


#print axioms estimate
#print axioms edge_price
end FH.RiskC
end

/-
At a fixed exterior only supports meeting the boundary, a new cap or a single parking station are charged.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open FH.BR FH.HX.Cu FH.RiskF.Surgery
open Classical
variable {Q V : Box} {S : Surgery} {rk : RankRule} {Φ : MPot} {ε : ℝ}
variable {U W Y : History} {M N : Marks} {E : ExtM} {X : Finset Cell}

abbrev zone (Q : Box) (E : ExtM) := sl Q (sX E)
abbrev hist (E : ExtM) := FH.HX.Cu.hs (sX E)
def marks (E : ExtM) (M : Marks) : Marks := FH.HX.Cu.mk (sX E) ++ M

theorem vision (Φ : MPot) (Q : Box) (E : ExtM) (M : Marks) (W : History) :
    PhiOnM Φ Q E M W = ∑' X, slice Φ (zone Q E) (hist E W) (marks E M) X := by
  cases E <;> simp [PhiOnM,zone,sX,hist,marks,sl,FH.HX.Cu.hs,FH.HX.Cu.mk,slice]

theorem zone_sum (g : Weak ε Φ) {r : Finset Cell → Prop}
    (k : ∀ X,r X → zone Q E X) (Y : History) (N : Marks) :
    Summable (slice Φ r Y N) := by
  obtain ⟨β,hm,hs⟩ := g.norm
  haveI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
  refine (FHGR.U.inc_sum (v:=fun X => Φ X Y N) (fun X => hm X _ _) hs (cellsOf Q) r
    fun X h t => ?_).1
  cases E with
  | open_ => exact inside_cell (Q:=Q) (k X h) fun z => t (by rw [z];exact g.empty _ _)
  | cond => exact meets_cell (Q:=Q) (k X h)

def site₀ (S : Surgery) : Cell := (S.sink.site,⌊S.sink.time⌋)
def barrier (S : Surgery) := insert (site₀ S) S.shell
theorem barrier_size (S : Surgery) : (barrier S).card ≤ S.charges + 1 :=
  (Finset.card_insert_le ..).trans (Nat.add_le_add_right S.shell_count 1)

def fringe (S : Surgery) (E : ExtM) (X : Finset Cell) :=
  zone S.Q E X ∧ (∀ z ∈ X, ¬ cm S.V z) ∧ site₀ S ∉ X

theorem match_fringe (h : S.Valid) (u : fringe S E X) :
    visible X (marks E S.graph.marks) = visible X (marks E S.G.marks) := by
  unfold visible marks
  rw [List.filter_append,List.filter_append]
  refine congrArg (List.append _) (S.avoid h ?_ ?_)
  · exact decide_eq_false u.2.2
  intro v k
  refine decide_eq_false ?_
  intro m
  exact u.2.1 _ m ⟨k.1,k.2.1.trans (Int.lt_floor_add_one _),(Int.floor_le _).trans_lt k.2.2⟩

def common (S : Surgery) (E : ExtM) (Φ : MPot) (U : History) :=
  ∑' X, slice Φ (fringe S E) (hist E U) (marks E S.G.marks) X

structure Linked (S : Surgery) (E : ExtM) (U W Y : History) (M N : Marks) : Prop where
  iw : ∀ X, Str S.V X → AgreeOn X (hist E W) Y
  ow : ∀ X, fringe S E X → AgreeOn X (hist E W) (hist E U)
  im : ∀ X, Str S.V X → (∀ z ∈ X,z ∉ S.capCells) → visible X (marks E M) = visible X N
  om : ∀ X, fringe S E X → visible X (marks E M) = visible X (marks E S.G.marks)

theorem clear_zone (h : S.Valid) (g : Weak ε Φ) (f : Linked S E U W Y M N)
    (X : Finset Cell) (a : ¬∃ z ∈ barrier S,z ∈ X) :
    slice Φ (zone S.Q E) (hist E W) (marks E M) X - slice Φ S.V.inside Y N X -
      slice Φ (fringe S E) (hist E U) (marks E S.G.marks) X = 0 := by
  unfold slice
  rcases X.eq_empty_or_nonempty with rfl|hx
  · simp [g.empty]
  by_cases co : FH.B.Conn X
  swap
  · simp [g.conn X co]
  have b : ∀ z ∈ X,z ∉ S.shell := fun z hz n => a ⟨z,Finset.mem_insert_of_mem n,hz⟩
  have v : site₀ S ∉ X := fun n => a ⟨_,Finset.mem_insert_self ..,n⟩
  by_cases m : ∃ z ∈ X, cm S.V z
  · obtain ⟨z,hz,k⟩ := m
    have c : ∀ z ∈ X,z ∉ bdC S.V := fun z hz u => b z hz (Finset.mem_union_left _ u)
    have d : ∀ z ∈ X,z ∉ S.capCells := fun z hz u => b z hz (Finset.mem_union_right _ u)
    have r := cm_str (cm_all co c hz k) c
    have rq : Str S.Q X := by
      intro y hy
      obtain ⟨l,t⟩ := r y hy
      exact ⟨h.sub.1 l,fun u hu => ⟨h.sub.2.1.trans_lt (t u hu).1,
        (t u hu).2.trans_le h.sub.2.2⟩⟩
    rw [if_pos (rq.sl (e:=sX E) hx),if_pos r.inside,
      if_neg (show ¬fringe S E X from fun m => m.2.1 _ hz k),
      g.reads X _ _ _ _ (f.iw _ r) (f.im _ r d),sub_self,sub_self]
  push_neg at m
  have ni : ¬ S.V.inside X := by
    obtain ⟨z,hz⟩ := hx
    exact fun i => m _ hz (ins_cm i hz)
  rw [if_neg ni,sub_zero]
  by_cases q : zone S.Q E X
  · have o : fringe S E X := ⟨q,m,v⟩
    rw [if_pos q,if_pos o,g.reads X _ _ _ _ (f.ow X o) (f.om X o),sub_self]
  rw [if_neg q,if_neg (show ¬fringe S E X from fun o => q o.1),sub_self]

#print axioms vision
#print axioms match_fringe
#print axioms clear_zone
end FH.RiskC
end

/-
The cut comparison with the given exterior, using the incidence norm of the live prefix.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open FH.BR FH.HX.Cu FH.RiskF.Surgery
open Classical
variable {Q V : Box} {S : Surgery} {rk : RankRule} {Φ : MPot} {ε : ℝ}
variable {U W Y : History} {M N : Marks} {E : ExtM} {X : Finset Cell}

theorem cut_cost (h : S.Valid) (g : Weak ε Φ) (f : Linked S E U W Y M N) :
    |PhiOnM Φ S.Q E M W - PhiOnM Φ S.V .open_ N Y - common S E Φ U| ≤ 3 * S.charges + 3 := by
  obtain ⟨β,b₁,b₂⟩ := g.norm
  have b₀ (X) := (abs_nonneg _).trans (b₁ X U M)
  obtain ⟨s,t⟩  := FH.HX.Sh.supp_sum b₀ b₂ (barrier S)
  let D := fun X => slice Φ (zone S.Q E) (hist E W) (marks E M) X - slice Φ S.V.inside Y N X -
    slice Φ (fringe S E) (hist E U) (marks E S.G.marks) X
  have u : ∀ X, |D X| ≤ 3 * (if ∃ z ∈ barrier S, z ∈ X then β X else 0) := by
    intro X
    by_cases a : ∃ z ∈ barrier S, z ∈ X
    · rw [if_pos a]
      have k (p : Finset Cell → Prop) (Y : History) (N : Marks) : |slice Φ p Y N X| ≤ β X := by
        unfold slice;split
        · exact b₁ X _ _
        rw [abs_zero];exact b₀ _
      unfold D
      exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
        (add_le_add (k _ _ _) (k _ _ _))) (k _ _ _)).trans (by linarith))
    unfold D
    rw [if_neg a,clear_zone h g f _ a,abs_zero,mul_zero]
  have i := zone_sum g (Q:=S.Q) (E:=E) (r:=zone S.Q E) (fun _ h => h) (hist E W) (marks E M)
  have j := zone_sum g (Q:=S.V) (E:=.open_) (r:=S.V.inside) (fun _ h => h) Y N
  have l := zone_sum g (Q:=S.Q) (E:=E) (r:=fringe S E) (fun _ h => h.1) (hist E U) (marks E S.G.marks)
  rw [vision]
  have v := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) u (s.mul_left 3)
  change |(∑' X, slice Φ (zone S.Q E) (hist E W) (marks E M) X) - (∑' X, slice Φ S.V.inside Y N X) - (∑' X, slice Φ (fringe S E) (hist E U) (marks E S.G.marks) X)| ≤ _
  rw [← i.tsum_sub j,← (i.sub j).tsum_sub l]
  change |∑' X,D X| ≤ _
  have r : |∑' X,D X| ≤ ∑' X, |D X| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=D) (by
      simpa only [Real.norm_eq_abs] using v)
  refine r.trans ((v.tsum_le_tsum u (s.mul_left 3)).trans ?_)
  rw [tsum_mul_left]
  rw [show 3*(S.charges:ℝ)+3 = 3*((S.charges:ℝ)+1) by ring]
  exact mul_le_mul_of_nonneg_left (t.trans ((mul_le_of_le_one_right (Nat.cast_nonneg _)
    g.small).trans (by exact_mod_cast barrier_size S))) (by norm_num)


#print axioms cut_cost
end FH.RiskC
end
