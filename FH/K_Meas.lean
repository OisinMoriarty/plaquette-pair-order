/-
FH.K_Meas: **`MeasOk` holds for every rank rule with measurable ranks, and one rule satisfies `RankOk`, `RankLoc` and `MeasOk`** (fields `rkB`, `rkL`, `meas` of `FH.R5.Assumed`). No axioms, no `sorry`.
-/
import FH.K_Tst
import FH.R5_All
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.K
open FH Classical
variable {Z : Type} [MeasurableSpace Z] {k : ℕ} {Q : Z → Box} {T : Z → Fin k → ℝ}

/-! ## The geometric flux -/
theorem seg_dm (hQ : QM Q) (P : Tile) {A B : Z → V3} (hA : Measurable A) (hB : Measurable B) : Dm fun z => segCross (Q z) P (A z) (B z) := by
  have fp : Measurable fun z => facePlane (Q z) P.f := by
    have i1 := (hQ.i.comp fun q => (q.1 : ℝ) - 1 / 2).measb
    have i2 := (hQ.i.comp fun q => (q.1 : ℝ) + q.2.2.1 - 1 / 2).measb
    have i3 := (hQ.i.comp fun q => (q.2.1 : ℝ) - 1 / 2).measb
    have i4 := (hQ.i.comp fun q => (q.2.1 : ℝ) + q.2.2.2.1 - 1 / 2).measb
    cases P.f
    exacts [i1, i2, i3, i4, hQ.t0, hQ.t1]
  have nr : ∀ {A : Z → V3}, Measurable A → Measurable fun z => nrm P.f (A z) := fun {A} hA => by
    cases P.f
    exacts [measurable_fst.comp hA, measurable_fst.comp hA, measurable_fst.comp (measurable_snd.comp hA), measurable_fst.comp (measurable_snd.comp hA), measurable_snd.comp (measurable_snd.comp hA), measurable_snd.comp (measurable_snd.comp hA)]
  have sg : ∀ {A : Z → V3}, Measurable A → Measurable fun z => inw P.f * (nrm P.f (A z) - facePlane (Q z) P.f) := fun hA => measurable_const.mul ((nr hA).sub fp)
  have sA := sg hA
  have sB := sg hB
  have th := sA.div (sA.sub sB)
  have a1 := measurable_fst.comp hA; have a2 := measurable_fst.comp (measurable_snd.comp hA); have a3 := measurable_snd.comp (measurable_snd.comp hA)
  have b1 := measurable_fst.comp hB; have b2 := measurable_fst.comp (measurable_snd.comp hB); have b3 := measurable_snd.comp (measurable_snd.comp hB)
  have mz := (a1.add (th.mul (b1.sub a1))).prodMk ((a2.add (th.mul (b2.sub a2))).prodMk (a3.add (th.mul (b3.sub a3))))
  have tg : ∀ {A : Z → V3}, Measurable A → Measurable fun z => tang P.f (A z) := fun {A} hA => by
    have a1 := measurable_fst.comp hA; have a2 := measurable_fst.comp (measurable_snd.comp hA); have a3 := measurable_snd.comp (measurable_snd.comp hA)
    cases P.f
    exacts [(a2.add_const _).prodMk a3, (a2.add_const _).prodMk a3, (a1.add_const _).prodMk a3, (a1.add_const _).prodMk a3, (a1.add_const _).prodMk (a2.add_const _), (a1.add_const _).prodMk (a2.add_const _)]
  unfold segCross
  exact .ite (reg_ms hQ P (tg mz)) (.ite ((measurableSet_lt measurable_const sA).inter (measurableSet_le sB measurable_const)) (.const _)
    (.ite ((measurableSet_le sA measurable_const).inter (measurableSet_lt measurable_const sB)) (.const _) (.const _))) (.const _)
theorem geo_meas (hQ : QM Q) (hT : Measurable T) (Pm : Params) (Qo lam G) (ev : Fin k → FreeEvent) (P : Tile) :
    Measurable fun z => geoFlux Pm ⟨Qo, lam, G, ⟨k, T z, ev⟩, false⟩ (Q z) P := by
  unfold geoFlux
  refine Measurable.add (Measurable.add ?_ ?_) ?_
  · obtain ⟨f, j, k1, k2⟩ := P
    cases f <;> simp only
    case tlo =>
      exact (((NP_dm hQ (hword_dm hT hQ.t0 Qo lam G ev) (P := ⟨.tlo, j, k1, k2⟩) rfl).pair (tsites_dm hQ (P := ⟨.tlo, j, k1, k2⟩) rfl)).comp fun q => -((q.1 : ℝ) - Pm.ν * (q.2).card)).measb
    case thi =>
      exact (((NP_dm hQ (hword_dm hT hQ.t1 Qo lam G ev) (P := ⟨.thi, j, k1, k2⟩) rfl).pair (tsites_dm hQ (P := ⟨.thi, j, k1, k2⟩) rfl)).comp fun q => ((q.1 : ℝ) - Pm.ν * (q.2).card)).measb
    all_goals exact measurable_const
  · simp only [Int.cast_sum]
    exact Finset.measurable_sum _ fun e _ => ((seg_dm hQ P measurable_const measurable_const).comp fun n => (((G.edge e).ne * n : ℤ) : ℝ)).measb
  · simp only [Int.cast_sum]
    refine Finset.measurable_sum _ fun i _ => ?_
    have mi : Measurable fun z => T z i := (measurable_pi_apply i).comp hT
    cases moveOrigin (ev i) with
    | none => exact measurable_const (a := ((0 : ℤ) : ℝ))
    | some p =>
      have c : ∀ x : Site, Measurable fun z => ((x.1, x.2, T z i) : V3) := fun x => measurable_const.prodMk (measurable_const.prodMk mi)
      exact ((seg_dm hQ P (c p.1) (c p.2)).comp fun n => (n : ℝ)).measb
theorem Fc_meas {rk : RankRule} (hrk : RkM rk) (hQ : QM Q) (hT : Measurable T) (Pm : Params) (Qo lam G) (ev : Fin k → FreeEvent) (P : Tile) :
    Measurable fun z => Fc rk Pm ⟨Qo, lam, G, ⟨k, T z, ev⟩, false⟩ (Q z) P := by
  obtain ⟨L, h⟩ := cand_RM hrk hQ hT Qo lam G ev
  exact Measurable.ite (nex_ms hT hQ h) (flux_dm hT hQ h Pm P).measb (geo_meas hQ hT Pm Qo lam G ev P)

/-! ## The weight -/
/-- measurable in the times of the actions -/
def PMeas (Φ : MPot) : Prop := ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m
theorem pot_meas {Φ : MPot} (hΦ : PMeas Φ) (X : Finset Cell) (w : Word) (m : Marks) (hT : Measurable T) {l : Z → List (ST k)} (hl : Dm l) :
    Measurable fun z => Φ X ⟨w, (l z).map (evT (T z))⟩ m := by
  refine hl.meas (G := fun l z => Φ X ⟨w, l.map (evT (T z))⟩ m) fun l => ?_
  have h := hΦ X w m l.length fun i => (l.get i).2
  have e : ∀ z, l.map (evT (T z)) = List.ofFn fun i : Fin l.length => (⟨tv (T z) (l.get i).1, (l.get i).2.1, (l.get i).2.2⟩ : Timed) := fun z => by
    rw [List.ofFn_eq_map]; conv_lhs => rw [← List.finRange_map_get l, List.map_map]
    rfl
  simp only [e]
  exact h.comp (measurable_pi_lambda _ fun i => tv_meas hT _)
theorem phi_meas {Φ : MPot} (hΦ : PMeas Φ) (Qo : Box) (ext : ExtM) (m : Marks) (w : Word) (hT : Measurable T) {l : Z → List (ST k)} (hl : Dm l) :
    Measurable fun z => PhiOnM Φ Qo ext m ⟨w, (l z).map (evT (T z))⟩ := by
  cases ext with
  | open_ =>
    refine meas_tsum (f := fun X z => if Qo.inside X then Φ X ⟨w, (l z).map (evT (T z))⟩ m else 0) fun X => ?_
    beta_reduce
    split_ifs
    · exact pot_meas hΦ X w m hT hl
    · exact measurable_const
  | cond h₀ m₀ =>
    refine meas_tsum (f := fun X z => if Qo.meets X then Φ X (merge h₀ ⟨w, (l z).map (evT (T z))⟩) (m₀ ++ m) else 0) fun X => ?_
    beta_reduce
    split_ifs
    · have e : ∀ z, merge h₀ ⟨w, (l z).map (evT (T z))⟩ = ⟨h₀.w, ((h₀.acts.map (fun a => ((.inl a.t, a.us, a.pin) : ST k)) ++ l z).mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1)).map (evT (T z))⟩ := fun z => by
        unfold merge; rw [← chron_map, List.map_append, List.map_map]
        congr 3
        conv_lhs => rw [← List.map_id h₀.acts]
        rfl
      simp only [e]
      exact pot_meas hΦ X _ _ hT (hl.bind (G := fun l z => (h₀.acts.map (fun a => ((.inl a.t, a.us, a.pin) : ST k)) ++ l).mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1)) fun l => sort_dm hT _)
    · exact measurable_const
theorem occ_meas (Qo : Box) (w : Word) (l : List (ST k)) : Measurable fun ts : Fin k → ℝ => occupation Qo w (l.map (evT ts)) := by
  have h : Measurable fun p : (Fin k → ℝ) × ℝ => (count Qo.sites (wordAt w (l.map (evT p.1)) p.2) : ℝ) :=
    ((word_dm (Z := (Fin k → ℝ) × ℝ) measurable_fst measurable_snd w (.const l)).comp fun v => (count Qo.sites v : ℝ)).measb
  unfold occupation
  simp only [intervalIntegral.integral_of_le (show Qo.t0 ≤ Qo.t1 from by unfold Box.t1; linarith [Qo.hlen])]
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc Qo.t0 Qo.t1))).measurable
theorem wt_meas (Pm : Params) (g : ℝ) (b : Fin 3 → ℝ) {Φ : MPot} (hΦ : PMeas Φ) (ext : ExtM) (m : Marks) (Qo : Box) (w w' : Word) (pres : List Timed) (ev : Fin k → FreeEvent) :
    Measurable fun ts : Fin k → ℝ => weight Pm g b (PhiOnM Φ Qo ext m) Qo w w' pres ts ev := by
  unfold weight
  simp only [allActs_eq]
  refine (sort_dm (T := fun ts : Fin k → ℝ => ts) measurable_id (symA pres ev)).meas (G := fun l ts =>
    let occ := occupation Qo w (l.map (evT ts))
    if (∀ i, (ev i).ok Qo.sites) ∧ ∃ v, run (l.map (evT ts)) w = some v ∧ ∀ x ∈ Qo.sites, v x = w' x then
      ENNReal.ofReal ((∏ i, amplitude Pm g (ev i)) * Real.exp (Pm.τ * Pm.μ * occ + ∑ i, b i * current Pm Qo ev occ i + PhiOnM Φ Qo ext m ⟨w, l.map (evT ts)⟩)) else 0) fun l => ?_
  simp only [run_map]
  have mo := occ_meas Qo w l
  refine Measurable.ite (.const _) (Measurable.ennreal_ofReal (measurable_const.mul (Real.measurable_exp.comp (((measurable_const.mul mo).add (Finset.measurable_sum _ fun i _ => measurable_const.mul ?_)).add
    (phi_meas hΦ Qo ext m w measurable_id (.const l)))))) measurable_const
  fin_cases i
  · exact measurable_const
  · exact measurable_const
  · exact mo.sub_const _

/-! ## The field `meas` -/
/-- **`MeasOk` from measurable ranks** -/
theorem measOk_of {rk : RankRule} (hrk : RkM rk) : U.MeasOk rk where
  adm := fun Pm H Qo lam G k ev ph x => by
    obtain ⟨L, h⟩ := cand_RM hrk (cand_QM ph x) (T := fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Qo lam G ev
    exact Measurable.ite (adm_ms measurable_fst (cand_QM ph x) h Pm H) measurable_const measurable_const
  no5 := fun Pm H Qo lam G k ev ph x => by
    obtain ⟨L, h⟩ := cand_RM hrk (cand_QM ph x) (T := fun z : (Fin k → ℝ) × ℝ × V3 => z.1) measurable_fst Qo lam G ev
    exact Measurable.ite ((excl_ms (cand_QM ph x)).compl.inter (pno5_ms measurable_fst (cand_QM ph x) h Pm H).compl) measurable_const measurable_const
  tr := fun c t Qo lam G k ev ph x => by
    have hQ := cand_QM (κ := Fin k → ℝ) ph x
    refine Measurable.ite (scr_ms hQ c.P c.H) measurable_const (Measurable.ennreal_ofReal ?_)
    unfold trace; simp only [Finset.sum_filter]
    refine Measurable.div (all_sum hQ c.P.B (f := fun P z => if P.width (cand ph x z.2.1 z.2.2) ≤ t * (cand ph x z.2.1 z.2.2).s then ((cand ph x z.2.1 z.2.2).s / P.width (cand ph x z.2.1 z.2.2)) ^ c.P.σ * P.width (cand ph x z.2.1 z.2.2) ^ 3 *
      hfun (Fc rk c.P ⟨Qo, lam, G, ⟨k, z.1, ev⟩, false⟩ (cand ph x z.2.1 z.2.2) P / P.width (cand ph x z.2.1 z.2.2) ^ 2) else 0) fun P => ?_) (TT_meas hQ c.P c.H)
    exact .ite (measurableSet_le (width_meas hQ P) (measurable_const.mul hQ.s)) ((((hQ.s.div (width_meas hQ P)).pow_const _).mul ((width_meas hQ P).pow_const _)).mul
      (hf_meas ((Fc_meas hrk hQ measurable_fst c.P Qo lam G ev P).div ((width_meas hQ P).pow_const _)))) measurable_const
  lev := fun c j Qo lam G k ev ph x => by
    have hQ := cand_QM (κ := Fin k → ℝ) ph x
    refine Measurable.ennreal_ofReal (Finset.measurable_sum _ fun P _ => ?_)
    exact ((hQ.s.div_const _).pow_const _).mul (hf_meas ((abs_m (Fc_meas hrk hQ measurable_fst c.P Qo lam G ev P)).div ((hQ.s.div_const _).pow_const _)))
  wt := fun c w hΦ k ev => wt_meas c.P c.g w.b hΦ.meas w.ext w.G.marks w.Q w.wall.wlo w.wall.whi _ ev

/-- **ONE rank rule for the fields `rkB`, `rkL`, `meas`** -/
theorem rank_common : ∃ rk₀ : B.RankRule, B.RankOk b₀ rk₀ ∧ BR.RankLoc rk₀ ∧ U.MeasOk (W.rkF rk₀) := ⟨rkK b₀, rkK_ok b₀, rkK_loc b₀, measOk_of (rkK_M b₀)⟩

/-- the types are those of the fields of `FH.R5.OnD` -/
example [FHGR.U.Item3] (T : R5.Tl) (Cf D rk₀ b cst) (o : R5.OnD T Cf D rk₀ b cst) : B.RankOk b₀ rk₀ ∧ BR.RankLoc rk₀ ∧ U.MeasOk (W.rkF rk₀) := ⟨o.rkB, o.rkL, o.meas⟩
#print axioms rank_common
end FH.K
