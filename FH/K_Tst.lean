/-
FH.K_Tst: fluxes, tests 1-7, admission, trace sums of a measurable family of records are measurable. No axioms, no `sorry`.
-/
import FH.K_Rec
import FH.R7_Ord
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.K
open FH Classical
variable {Z : Type} [MeasurableSpace Z] {k : ℕ} {Q : Z → Box} {T : Z → Fin k → ℝ} {R : Z → Record} {L : Z → List (SA k)}

theorem abs_m {f : Z → ℝ} (h : Measurable f) : Measurable fun z => |f z| := measurable_norm.comp h
theorem tpl_meas (hQ : QM Q) (j i : ℕ) : Measurable fun z => tplane (Q z) j i := hQ.t0.add ((hQ.len.mul_const _).div_const _)
theorem ms_ico {a b c : Z → ℝ} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) : MeasurableSet {z | a z ∈ Set.Ico (b z) (c z)} :=
  (measurableSet_le hb ha).inter (measurableSet_lt ha hc)
theorem ivl1_ms (hQ : QM Q) (j i : ℕ) {a : Z → ℝ} (ha : Measurable a) : MeasurableSet {z | a z ∈ ivl1 (Q z) j i} := by
  have := fun i => (hQ.i.comp fun q => (xplane q.2.2.2.2.o.1 q.2.2.2.2.up1 q.1 (q.1 + q.2.2.1) j i : ℝ)).measb
  exact ms_ico ha (this i) (this (i + 1))
theorem ivl2_ms (hQ : QM Q) (j i : ℕ) {a : Z → ℝ} (ha : Measurable a) : MeasurableSet {z | a z ∈ ivl2 (Q z) j i} := by
  have := fun i => (hQ.i.comp fun q => (xplane q.2.2.2.2.o.2 q.2.2.2.2.up2 q.2.1 (q.2.1 + q.2.2.2.1) j i : ℝ)).measb
  exact ms_ico ha (this i) (this (i + 1))
theorem reg_ms (hQ : QM Q) (P : Tile) {p : Z → ℝ × ℝ} (hp : Measurable p) : MeasurableSet {z | p z ∈ P.region (Q z)} := by
  obtain ⟨f, j, k1, k2⟩ := P
  have h1 := measurable_fst.comp hp
  have h2 := measurable_snd.comp hp
  have t : MeasurableSet {z | (p z).2 ∈ ivlt (Q z) j k2} := ms_ico h2 (tpl_meas hQ _ _) (tpl_meas hQ _ _)
  cases f
  · exact (ivl2_ms hQ j k1 h1).inter t
  · exact (ivl2_ms hQ j k1 h1).inter t
  · exact (ivl1_ms hQ j k1 h1).inter t
  · exact (ivl1_ms hQ j k1 h1).inter t
  · exact (ivl1_ms hQ j k1 h1).inter (ivl2_ms hQ j k2 h2)
  · exact (ivl1_ms hQ j k1 h1).inter (ivl2_ms hQ j k2 h2)
def tsφ (q : Finset Site × Set (ℝ × ℝ)) : Finset Site := q.1.filter fun x : Site => ((x.1 : ℝ), (x.2 : ℝ)) ∈ q.2
theorem tsites_dm (hQ : QM Q) {P : Tile} (hP : P.f.temporal = true) : Dm fun z => P.sites (Q z) :=
  Dm.comp (hQ.sites.pair (hQ.regT hP P.j P.k1 P.k2)) (tsφ)
theorem width_meas (hQ : QM Q) (P : Tile) : Measurable fun z => P.width (Q z) := hQ.s.div_const _

/-- symbols of the actions on a tile -/
theorem onTile_eq (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (P : Tile) : ∃ l : Z → List (SA k), Dm l ∧ ∀ z, onTile (Q z) (R z) P = (l z).map (evA (T z)) := by
  refine ⟨fun z => (L z).filter fun b => decide ((evA (T z) b).f = P.f ∧ (evA (T z) b).foot ∈ P.region (Q z)), ?_, fun z => ?_⟩
  · exact h.sy.bind (G := fun l z => l.filter fun b => decide ((evA (T z) b).f = P.f ∧ (evA (T z) b).foot ∈ P.region (Q z))) fun l =>
      Dm.lfilter l (p := fun z b => (evA (T z) b).f = P.f ∧ (evA (T z) b).foot ∈ P.region (Q z)) fun b => by
        simp only [evA_f]; exact (MeasurableSet.const _).inter (reg_ms hQ P (evA_foot hT b))
  · unfold onTile; rw [h.acts, List.filter_map]; rfl
theorem sumDn_map (ts : Fin k → ℝ) (l : List (SA k)) : sumDn (l.map (evA ts)) = (l.map fun b => b.u.dn).sum := by
  unfold sumDn; rw [List.map_map]; congr 1; refine List.map_congr_left fun b _ => ?_; simp
theorem KP_dm (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (P : Tile) : Dm fun z => KP (Q z) (R z) P := by
  obtain ⟨l, hl, e⟩ := onTile_eq hT hQ h P
  unfold KP; simp only [e, List.length_map]; exact hl.comp List.length
theorem onDn_dm (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (P : Tile) : Dm fun z => sumDn (onTile (Q z) (R z) P) := by
  obtain ⟨l, hl, e⟩ := onTile_eq hT hQ h P
  simp only [e, sumDn_map]; exact hl.comp fun l => (l.map fun b => b.u.dn).sum
theorem NP_dm (hQ : QM Q) {w : Z → Word} (hw : Dm w) {P : Tile} (hP : P.f.temporal = true) : Dm fun z => NP (Q z) (w z) P := (tsites_dm hQ hP).map2 hw count
theorem flux_dm (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (P : Tile) : Dm fun z => flux Pm (Q z) (R z) P := by
  obtain ⟨f, j, k1, k2⟩ := P
  have o := onDn_dm hT hQ h ⟨f, j, k1, k2⟩
  cases f
  case tlo =>
    exact (((NP_dm hQ h.lo (P := ⟨.tlo, j, k1, k2⟩) rfl).pair (tsites_dm hQ (P := ⟨.tlo, j, k1, k2⟩) rfl)).pair o).comp fun q => -((q.1.1 : ℝ) - Pm.ν * (q.1.2).card) - (q.2 : ℝ)
  case thi =>
    exact (((NP_dm hQ h.hi (P := ⟨.thi, j, k1, k2⟩) rfl).pair (tsites_dm hQ (P := ⟨.thi, j, k1, k2⟩) rfl)).pair o).comp fun q => ((q.1.1 : ℝ) - Pm.ν * (q.1.2).card) - (q.2 : ℝ)
  all_goals exact o.comp fun n => -(n : ℝ)
theorem count_dm (hQ : QM Q) {w : Z → Word} (hw : Dm w) : Dm fun z => count (Q z).sites (w z) := hQ.sites.map2 hw count
theorem par_dm (hQ : QM Q) {w : Z → Word} (hw : Dm w) : Dm fun z => parity (Q z).sites (w z) := hQ.sites.map2 hw parity
theorem net_dm (hQ : QM Q) (h : RM T R L) : Dm fun z => netCount (Q z) (R z) := by
  unfold netCount; simp only [h.acts, sumDn_map]
  exact (((count_dm hQ h.hi).pair (count_dm hQ h.lo)).pair h.sy).comp fun q => q.1.1 - q.1.2 - (q.2.map fun b => b.u.dn).sum
theorem netp_dm (hQ : QM Q) (h : RM T R L) : Dm fun z => netParity (Q z) (R z) := by
  unfold netParity; simp only [h.acts, List.map_map]
  have := (((par_dm hQ h.hi).pair (par_dm hQ h.lo)).pair h.sy).comp fun q => q.1.1 - q.1.2 - (q.2.map fun b => b.u.dpar).sum
  have e : ∀ z, ((L z).map ((fun a : Action => a.u.dpar) ∘ evA (T z))) = (L z).map fun b => b.u.dpar := fun z => List.map_congr_left fun b _ => by simp
  simp only [e]; exact this

/-- conditions on all actions -/
theorem ms_acts (h : RM T R L) {p : Action → Z → Prop} (hp : ∀ b : SA k, MeasurableSet {z | p (evA (T z) b) z}) : MeasurableSet {z | ∀ a ∈ (R z).acts, p a z} := by
  simp only [h.acts, List.forall_mem_map]
  exact h.sy.set (p := fun l z => ∀ b ∈ l, p (evA (T z) b) z) fun l => ms_forall_list l hp
/-- the clock list -/
theorem clock_eq (h : RM T R L) : ∃ l : Z → List (SA k), Dm l ∧ ∀ z, (R z).clock = (l z).map fun b => (evA (T z) b).t := by
  refine ⟨fun z => (L z).filter fun b => decide (b.kd ≠ .added), h.sy.comp fun l => l.filter fun b => decide (b.kd ≠ .added), fun z => ?_⟩
  unfold Record.clock; rw [h.acts, List.filter_map, List.map_map]
  have : (((fun a : Action => decide (a.kind ≠ .added)) ∘ evA (T z))) = fun b => decide (b.kd ≠ .added) := by funext b; simp
  rw [this]; rfl

theorem ms_ioo (hQ : QM Q) {t : Z → ℝ} (ht : Measurable t) : MeasurableSet {z | (Q z).t0 < t z} ∧ MeasurableSet {z | t z < (Q z).t1} := ⟨measurableSet_lt hQ.t0 ht, measurableSet_lt ht hQ.t1⟩
theorem wf_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) : MeasurableSet {z | WellFormed (Q z) (R z)} := by
  unfold WellFormed
  refine ms_acts h (p := fun a z => a.u.x ∈ (Q z).sites ∧ (Q z).t0 < a.t ∧ a.t < (Q z).t1 ∧ (a.kind = .half → a.f.temporal = false ∧ |a.u.dn| = 1) ∧ (a.kind ≠ .added → match a.f with
      | .x1lo => a.foot = ((a.u.x.2 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.1 = (Q z).x1)
      | .x1hi => a.foot = ((a.u.x.2 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.1 = (Q z).x1 + (Q z).L1 - 1)
      | .x2lo => a.foot = ((a.u.x.1 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.2 = (Q z).x2)
      | .x2hi => a.foot = ((a.u.x.1 : ℝ), a.t) ∧ (a.kind = .half → a.u.x.2 = (Q z).x2 + (Q z).L2 - 1)
      | .tlo | .thi => a.foot = ((a.u.x.1 : ℝ), (a.u.x.2 : ℝ)))) fun b => ?_
  have mt := evA_t hT b
  have mf := evA_foot hT b
  have e1 : ∀ x : Site, MeasurableSet {z | (evA (T z) b).foot = ((x.2 : ℝ), (evA (T z) b).t)} := fun x => measurableSet_eq_fun mf (measurable_const.prodMk mt)
  have e2 : ∀ x : Site, MeasurableSet {z | (evA (T z) b).foot = ((x.1 : ℝ), (evA (T z) b).t)} := fun x => measurableSet_eq_fun mf (measurable_const.prodMk mt)
  have im : ∀ (q : Prop) {p : Z → Prop}, MeasurableSet {z | p z} → MeasurableSet {z | q → p z} := fun q p hp => by
    by_cases hq : q <;> simp [hq, hp]
  simp only [evA_u, evA_kd, evA_f]
  refine (hQ.sites.pre {S | b.u.x ∈ S}).inter ((ms_ioo hQ mt).1.inter ((ms_ioo hQ mt).2.inter ((MeasurableSet.const _).inter (im _ ?_))))
  cases b.f <;> simp only
  · exact (e1 _).inter (im _ (hQ.i.pre {q | b.u.x.1 = q.1}))
  · exact (e1 _).inter (im _ (hQ.i.pre {q | b.u.x.1 = q.1 + q.2.2.1 - 1}))
  · exact (e2 _).inter (im _ (hQ.i.pre {q | b.u.x.2 = q.2.1}))
  · exact (e2 _).inter (im _ (hQ.i.pre {q | b.u.x.2 = q.2.1 + q.2.2.2.1 - 1}))
  · exact measurableSet_eq_fun mf measurable_const
  · exact measurableSet_eq_fun mf measurable_const
theorem added_ms (h : RM T R L) : MeasurableSet {z | (R z).added = []} := by
  have : ∀ z, (R z).added = [] ↔ ∀ a ∈ (R z).acts, a.kind ≠ .added := fun z => by simp [Record.added]
  simp only [this]
  exact ms_acts h (p := fun a _ => a.kind ≠ .added) fun b => by simp only [evA_kd]; exact .const _
theorem gap_ms {a : Z → ℝ} (ha : Measurable a) (j : ℤ) : MeasurableSet {z | η < |a z - j|} := measurableSet_lt measurable_const (abs_m (ha.sub_const _))
theorem nex_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) : MeasurableSet {z | NotExcluded (Q z) (R z)} := by
  unfold NotExcluded
  have h1 : MeasurableSet {z | ∀ j : ℤ, η < |(Q z).t0 - j| ∧ η < |(Q z).t1 - j|} := by
    simp only [Set.setOf_forall]
    exact .iInter fun j => (gap_ms hQ.t0 j).inter (gap_ms hQ.t1 j)
  exact h1.inter (ms_acts h (p := fun a z => a.t ≠ (Q z).t0 ∧ a.t ≠ (Q z).t1) fun b => (measurableSet_eq_fun (evA_t hT b) hQ.t0).compl.inter (measurableSet_eq_fun (evA_t hT b) hQ.t1).compl)
theorem excl_ms (hQ : QM Q) : MeasurableSet {z | Excl (Q z)} := by
  unfold Excl; simp only [Set.setOf_exists]
  exact .iUnion fun j => (measurableSet_le (abs_m (hQ.t0.sub_const _)) measurable_const).union (measurableSet_le (abs_m (hQ.t1.sub_const _)) measurable_const)
theorem test1_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (H : ℝ≥0∞) : MeasurableSet {z | test1 H (Q z) (R z)} := by
  have c : Dm fun z => (R z).caps.length := by
    have e : ∀ z, (R z).caps.length = ((L z).filter fun b => decide (b.kd = .cap)).length := fun z => by
      unfold Record.caps; rw [h.acts, List.filter_map, List.length_map]
      congr 2; funext b; simp
    simp only [e]; exact h.sy.comp fun l => (l.filter fun b => decide (b.kd = .cap)).length
  exact (nex_ms hT hQ h).inter (((c.pair hQ.ms).pre {q | q.1 ≤ q.2}).inter (((netp_dm hQ h).2 0).inter ((net_dm hQ h).pre {n | H = ⊤ → n = 0})))

theorem scr_ms (hQ : QM Q) (Pm : Params) (H : ℝ≥0∞) : MeasurableSet {z | Screened Pm H (Q z).s} := measurableSet_le measurable_const (hQ.s.pow_const _).ennreal_ofReal
theorem TT_meas (hQ : QM Q) (Pm : Params) (H : ℝ≥0∞) : Measurable fun z => TT Pm H (Q z).s :=
  (((hQ.s.pow_const _).max ((hQ.s.pow_const _).min measurable_const)).pow_const 2).mul (hQ.s.pow_const 3)
theorem hf_meas {f : Z → ℝ} (h : Measurable f) : Measurable fun z => hfun (f z) := (h.pow_const 2).min (abs_m h)
theorem qA_meas (hQ : QM Q) (Pm : Params) : Measurable fun z => qAp Pm (Q z).s := (Real.measurable_exp.comp (hQ.s.pow_const _).neg)
theorem test2_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (c : Tol) : MeasurableSet {z | test2 Pm c (Q z) (R z)} := by
  unfold test2
  refine (hQ.lev Pm.B).set (p := fun J z => ((∑ P ∈ tilesAt J, KP (Q z) (R z) P : ℕ) : ℝ) ≤ c.mult * (Q z).s ^ (2 + 3 * Pm.σ)) fun J => measurableSet_le ?_ (measurable_const.mul (hQ.s.pow_const _))
  simp only [Nat.cast_sum]
  exact Finset.measurable_sum _ fun P _ => ((KP_dm hT hQ h P).comp fun n => (n : ℝ)).measb
theorem ms_all_nat {p : ℕ → ℕ → Z → Prop} {N : Z → ℕ} (hN : Dm N) (h : ∀ n i, MeasurableSet {z | p n i z}) : MeasurableSet {z | ∀ i ≤ 2 ^ N z, p (N z) i z} :=
  hN.set (p := fun n z => ∀ i ≤ 2 ^ n, p n i z) fun n => by
    simp only [Set.setOf_forall]; exact .iInter fun i => .iInter fun _ => h n i
/-- R7: the order of the caps has to be tested at the times of the list only -/
theorem preB_fin (l : List Action) : (∀ θ : ℝ, |sumDn (l.filter fun a => decide (a.t < θ))| ≤ |sumDn l| + 1 ∧ |sumDn (l.filter fun a => decide (θ ≤ a.t))| ≤ |sumDn l| + 1) ↔
    ∀ b ∈ l, |sumDn (l.filter fun a => decide (a.t < b.t))| ≤ |sumDn l| + 1 ∧ |sumDn (l.filter fun a => decide (b.t ≤ a.t))| ≤ |sumDn l| + 1 := by
  refine ⟨fun h b _ => h b.t, fun h θ => ?_⟩
  by_cases hn : ∃ a ∈ l, θ ≤ a.t
  · obtain ⟨b, hb, hm⟩ := (l.toFinset.filter fun a => θ ≤ a.t).exists_min_image (fun a => a.t) (by obtain ⟨a, h1, h2⟩ := hn; exact ⟨a, by simp [h1, h2]⟩)
    simp only [Finset.mem_filter, List.mem_toFinset] at hb hm
    have e : ∀ a ∈ l, (a.t < θ ↔ a.t < b.t) := fun a ha => ⟨fun k => k.trans_le hb.2, fun k => by by_contra c; exact absurd (hm a ⟨ha, not_lt.1 c⟩) (not_le.2 k)⟩
    have f1 : l.filter (fun a => decide (a.t < θ)) = l.filter fun a => decide (a.t < b.t) := List.filter_congr fun a ha => by rw [decide_eq_decide]; exact e a ha
    have f2 : l.filter (fun a => decide (θ ≤ a.t)) = l.filter fun a => decide (b.t ≤ a.t) := List.filter_congr fun a ha => by rw [decide_eq_decide, ← not_lt, ← not_lt, e a ha]
    rw [f1, f2]
    exact h b hb.1
  · push_neg at hn
    rw [List.filter_eq_self.2 fun a ha => by simpa using hn a ha, List.filter_eq_nil_iff.2 fun a ha => by simpa using hn a ha]
    have := abs_nonneg (sumDn l)
    exact ⟨by linarith, by simp only [sumDn, List.map_nil, List.sum_nil, abs_zero] at this ⊢; linarith⟩
theorem capOrd_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (g0 : ℕ) : MeasurableSet {z | CapOrd g0 (Q z) (R z)} := by
  unfold CapOrd allTiles
  refine (hQ.lev g0).set (p := fun J z => ∀ P ∈ (Finset.range (J + 1)).biUnion tilesAt, P.f.temporal = true → ∀ θ : ℝ,
    |sumDn ((capsOn (Q z) (R z) P).filter fun a => decide (a.t < θ))| ≤ |sumDn (capsOn (Q z) (R z) P)| + 1 ∧
    |sumDn ((capsOn (Q z) (R z) P).filter fun a => decide (θ ≤ a.t))| ≤ |sumDn (capsOn (Q z) (R z) P)| + 1) fun J => ?_
  simp only [Set.setOf_forall, preB_fin]
  refine .biInter (Finset.countable_toSet _) fun P _ => .iInter fun _ => ?_
  obtain ⟨l, hl, e⟩ := onTile_eq hT hQ h P
  have ec : ∀ z, capsOn (Q z) (R z) P = ((l z).filter fun b => decide (b.kd = .cap)).map (evA (T z)) := fun z => by
    unfold capsOn; rw [e, List.filter_map]; congr 2; funext b; simp
  have hl' : Dm fun z => (l z).filter fun b => decide (b.kd = .cap) := hl.comp fun l => l.filter fun b => decide (b.kd = .cap)
  have key : MeasurableSet {z | ∀ b ∈ (l z).filter fun b => decide (b.kd = .cap), |sumDn ((((l z).filter fun b => decide (b.kd = .cap)).map (evA (T z))).filter fun a => decide (a.t < (evA (T z) b).t))| ≤ |sumDn (((l z).filter fun b => decide (b.kd = .cap)).map (evA (T z)))| + 1 ∧
      |sumDn ((((l z).filter fun b => decide (b.kd = .cap)).map (evA (T z))).filter fun a => decide ((evA (T z) b).t ≤ a.t))| ≤ |sumDn (((l z).filter fun b => decide (b.kd = .cap)).map (evA (T z)))| + 1} := by
    refine hl'.set (p := fun l z => ∀ b ∈ l, |sumDn ((l.map (evA (T z))).filter fun a => decide (a.t < (evA (T z) b).t))| ≤ |sumDn (l.map (evA (T z)))| + 1 ∧
      |sumDn ((l.map (evA (T z))).filter fun a => decide ((evA (T z) b).t ≤ a.t))| ≤ |sumDn (l.map (evA (T z)))| + 1) fun l => ms_forall_list l fun b => ?_
    have d1 : Dm fun z => l.filter fun a => decide ((evA (T z) a).t < (evA (T z) b).t) := Dm.lfilter l (p := fun z a => (evA (T z) a).t < (evA (T z) b).t) fun a => measurableSet_lt (evA_t hT a) (evA_t hT b)
    have d2 : Dm fun z => l.filter fun a => decide ((evA (T z) b).t ≤ (evA (T z) a).t) := Dm.lfilter l (p := fun z a => (evA (T z) b).t ≤ (evA (T z) a).t) fun a => measurableSet_le (evA_t hT b) (evA_t hT a)
    have e1 : ∀ z, (l.map (evA (T z))).filter (fun a => decide (a.t < (evA (T z) b).t)) = (l.filter fun a => decide ((evA (T z) a).t < (evA (T z) b).t)).map (evA (T z)) := fun z => by rw [List.filter_map]; rfl
    have e2 : ∀ z, (l.map (evA (T z))).filter (fun a => decide ((evA (T z) b).t ≤ a.t)) = (l.filter fun a => decide ((evA (T z) b).t ≤ (evA (T z) a).t)).map (evA (T z)) := fun z => by rw [List.filter_map]; rfl
    simp only [e1, e2, sumDn_map]
    exact (d1.pre {m | |(m.map fun b => b.u.dn).sum| ≤ |(l.map fun b => b.u.dn).sum| + 1}).inter (d2.pre {m | |(m.map fun b => b.u.dn).sum| ≤ |(l.map fun b => b.u.dn).sum| + 1})
  convert key using 1
  ext z; simp only [ec, List.forall_mem_map, Set.mem_iInter, Set.mem_setOf_eq]
theorem test3_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) : MeasurableSet {z | test3 Pm (Q z) (R z)} := by
  obtain ⟨l, hl, e⟩ := clock_eq h
  unfold test3; simp only [e]
  refine MeasurableSet.inter (MeasurableSet.inter ?_ (capOrd_ms hT hQ h Pm.B)) ?_
  · refine hl.set (p := fun l z => (l.map fun b => (evA (T z) b).t).Nodup) fun l => ?_
    simp only [List.Nodup, List.pairwise_map]
    exact ms_pairwise l fun a b => (measurableSet_eq_fun (evA_t hT a) (evA_t hT b)).compl
  · simp only [List.forall_mem_map]
    refine hl.set (p := fun l z => ∀ b ∈ l, ∀ i ≤ 2 ^ lastLevel Pm.B (Q z).s, qAp Pm (Q z).s ≤ |(evA (T z) b).t - tplane (Q z) (lastLevel Pm.B (Q z).s) i|) fun l => ms_forall_list l fun b => ?_
    exact ms_all_nat (p := fun n i z => qAp Pm (Q z).s ≤ |(evA (T z) b).t - tplane (Q z) n i|) (hQ.lev Pm.B) fun n i => measurableSet_le (qA_meas hQ Pm) (abs_m ((evA_t hT b).sub (tpl_meas hQ n i)))
theorem test4_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (c : Tol) (H : ℝ≥0∞) : MeasurableSet {z | test4 Pm c H (Q z) (R z)} := by
  obtain ⟨l, hl, e⟩ := clock_eq h
  unfold test4; simp only [e]
  refine measurableSet_le ?_ (measurable_const.mul (Measurable.ite (scr_ms hQ Pm H) (hQ.s.pow_const _) (((hQ.s.pow_const _).mul (TT_meas hQ Pm H)).div hQ.s)))
  refine hl.meas (G := fun l z => ((gaps (l.map fun b => (evA (T z) b).t)).map fun g => logp (qAp Pm (Q z).s / g)).sum) fun l => ?_
  have es : ∀ z, (l.map fun b => (evA (T z) b).t).mergeSort (fun a b => decide (a ≤ b)) = (l.mergeSort fun a b => decide ((evA (T z) a).t ≤ (evA (T z) b).t)).map fun b => (evA (T z) b).t :=
    fun z => by rw [List.map_mergeSort]; intros; rfl
  unfold gaps; simp only [es]
  have ds : Dm fun z => l.mergeSort fun a b => decide ((evA (T z) a).t ≤ (evA (T z) b).t) := .sort l fun a b => by simpa using measurableSet_le (evA_t hT a) (evA_t hT b)
  refine ds.meas (G := fun l z => ((((l.map fun b => (evA (T z) b).t).zip (l.map fun b => (evA (T z) b).t).tail).map fun q => q.2 - q.1).map fun g => logp (qAp Pm (Q z).s / g)).sum) fun l => ?_
  have ez : ∀ z, (l.map fun b => (evA (T z) b).t).zip (l.map fun b => (evA (T z) b).t).tail = (l.zip l.tail).map fun p => ((evA (T z) p.1).t, (evA (T z) p.2).t) := fun z => by
    rw [← List.map_tail, List.zip_map]; rfl
  simp only [ez, List.map_map]
  exact meas_list_sum (l.zip l.tail) (f := fun p z => logp (qAp Pm (Q z).s / ((evA (T z) p.2).t - (evA (T z) p.1).t))) fun p =>
    measurable_const.max (Real.measurable_log.comp ((qA_meas hQ Pm).div ((evA_t hT _).sub (evA_t hT _))))
theorem all_sum (hQ : QM Q) (g0 : ℕ) {f : Tile → Z → ℝ} (hf : ∀ P, Measurable (f P)) : Measurable fun z => ∑ P ∈ allTiles g0 (Q z), f P z :=
  (hQ.lev g0).meas (G := fun J z => ∑ P ∈ (Finset.range (J + 1)).biUnion tilesAt, f P z) fun J => Finset.measurable_sum _ fun P _ => hf P
theorem test5_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (c : Tol) (H : ℝ≥0∞) : MeasurableSet {z | test5 Pm c H (Q z) (R z)} := by
  unfold test5
  refine measurableSet_le (Measurable.div (all_sum hQ Pm.B (f := fun P z => ((Q z).s / P.width (Q z)) ^ Pm.σ * P.width (Q z) ^ 3 * hfun (flux Pm (Q z) (R z) P / P.width (Q z) ^ 2)) fun P => ?_) (TT_meas hQ Pm H)) measurable_const
  exact (((hQ.s.div (width_meas hQ P)).pow_const _).mul ((width_meas hQ P).pow_const _)).mul (hf_meas ((flux_dm hT hQ h Pm P).measb.div ((width_meas hQ P).pow_const _)))

/-- a real threshold on finitely many times: only finitely many thresholds matter -/
theorem exists_thr {β : Type*} (l : List β) (t : β → ℝ) (p : (β → Bool) → Prop) (hp : ∀ q q' : β → Bool, (∀ b ∈ l, q b = q' b) → p q → p q') :
    (∃ θ : ℝ, p fun b => decide (t b < θ)) ↔ p (fun _ => true) ∨ ∃ c ∈ l, p fun b => decide (t b < t c) := by
  constructor
  · rintro ⟨θ, h⟩
    by_cases hall : ∀ b ∈ l, t b < θ
    · exact .inl (hp _ _ (fun b hb => by simp [hall b hb]) h)
    · push_neg at hall
      obtain ⟨c, hc, hmin⟩ := (l.toFinset.filter fun b => θ ≤ t b).exists_min_image t (by obtain ⟨b, hb, h⟩ := hall; exact ⟨b, by simp [hb, h]⟩)
      simp only [Finset.mem_filter, List.mem_toFinset] at hc hmin
      refine .inr ⟨c, hc.1, hp _ _ (fun b hb => ?_) h⟩
      simp only [decide_eq_decide]
      constructor
      · intro h; linarith [hc.2]
      · intro h; by_contra hn; exact absurd (hmin b ⟨hb, not_lt.1 hn⟩) (not_le.2 h)
  · rintro (h | ⟨c, _, h⟩)
    · obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ b ∈ l, t b < M := by
        clear hp h
        induction l with
        | nil => exact ⟨0, by simp⟩
        | cons a l ih =>
          obtain ⟨M, hM⟩ := ih
          refine ⟨max M (t a + 1), fun b hb => ?_⟩
          rcases List.mem_cons.1 hb with rfl | hb
          · exact lt_of_lt_of_le (by linarith) (le_max_right _ _)
          · exact (hM b hb).trans_le (le_max_left _ _)
      exact ⟨M, hp _ _ (fun b hb => by simp [hM b hb]) h⟩
    · exact ⟨t c, h⟩
theorem ms_imp {p q : Z → Prop} (hp : MeasurableSet {z | p z}) (hq : MeasurableSet {z | q z}) : MeasurableSet {z | p z → q z} := by
  have e : {z | p z → q z} = {z | p z}ᶜ ∪ {z | q z} := by ext z; simp [imp_iff_not_or]
  rw [e]; exact hp.compl.union hq
theorem bad_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (hh : ℝ) (P : Tile) : MeasurableSet {z | Bad Pm hh (Q z) (R z) P} := by
  have mw : Measurable fun z => hh * P.width (Q z) ^ 2 := measurable_const.mul ((width_meas hQ P).pow_const _)
  unfold Bad
  by_cases hP : P.f.temporal = true
  · simp only [hP, if_true]
    have w : Dm fun z => if P.f = .tlo then (R z).wlo else (R z).whi := by split_ifs; exacts [h.lo, h.hi]
    refine MeasurableSet.union (measurableSet_lt mw (abs_m ?_)) (MeasurableSet.union (measurableSet_lt mw (abs_m (flux_dm hT hQ h Pm P).measb)) (((tsites_dm hQ hP).pair w).pre {q | ¬ Mobile q.1 q.2}))
    exact (((NP_dm hQ w hP).pair (tsites_dm hQ hP)).comp fun q => (q.1 : ℝ) - Pm.ν * (q.2).card).measb
  · simp only [Bool.not_eq_true] at hP
    simp only [hP, Bool.false_eq_true, if_false]
    obtain ⟨l, hl, e⟩ := onTile_eq hT hQ h P
    simp only [e]
    refine hl.set (p := fun l z => ∃ θ : ℝ, |(sumDn ((l.map (evA (T z))).filter fun a => decide (a.t < θ)) : ℝ)| > hh * P.width (Q z) ^ 2 ∨ |(sumDn ((l.map (evA (T z))).filter fun a => decide (θ ≤ a.t)) : ℝ)| > hh * P.width (Q z) ^ 2) fun l => ?_
    let S : (SA k → Bool) → ℤ := fun q => ((l.filter q).map fun b => b.u.dn).sum
    let S' : (SA k → Bool) → ℤ := fun q => ((l.filter fun b => !q b).map fun b => b.u.dn).sum
    have e1 : ∀ z θ, sumDn ((l.map (evA (T z))).filter fun a => decide (a.t < θ)) = S fun b => decide ((evA (T z) b).t < θ) := fun z θ => by rw [List.filter_map, sumDn_map]; rfl
    have e2 : ∀ z θ, sumDn ((l.map (evA (T z))).filter fun a => decide (θ ≤ a.t)) = S' fun b => decide ((evA (T z) b).t < θ) := fun z θ => by
      rw [List.filter_map, sumDn_map]
      show _ = ((l.filter fun b => !decide ((evA (T z) b).t < θ)).map fun b => b.u.dn).sum
      congr 3; funext b; simp [← not_lt]
    simp only [e1, e2]
    have key := fun z => exists_thr l (fun b => (evA (T z) b).t) (fun q => |(S q : ℝ)| > hh * P.width (Q z) ^ 2 ∨ |(S' q : ℝ)| > hh * P.width (Q z) ^ 2) (fun q q' hq => by
      have a1 : S q = S q' := by show ((l.filter q).map _).sum = ((l.filter q').map _).sum; rw [List.filter_congr hq]
      have a2 : S' q = S' q' := by
        show ((l.filter _).map _).sum = ((l.filter _).map _).sum; rw [List.filter_congr fun b hb => by rw [hq b hb]]
      intro hx; simpa only [a1, a2] using hx)
    simp only [key]
    have fin : ∀ {q : Z → SA k → Bool}, (Dm fun z => S (q z)) → (Dm fun z => S' (q z)) → MeasurableSet {z | |(S (q z) : ℝ)| > hh * P.width (Q z) ^ 2 ∨ |(S' (q z) : ℝ)| > hh * P.width (Q z) ^ 2} := fun a b =>
      (measurableSet_lt mw (a.comp fun n => |(n : ℝ)|).measb).union (measurableSet_lt mw (b.comp fun n => |(n : ℝ)|).measb)
    refine MeasurableSet.union (fin (.const _) (.const _)) (ms_exists_list l fun c => fin ?_ ?_)
    · exact (Dm.lfilter l (p := fun z b => (evA (T z) b).t < (evA (T z) c).t) fun b => measurableSet_lt (evA_t hT b) (evA_t hT c)).comp fun l => (l.map fun b => b.u.dn).sum
    · have h0 : Dm fun z => l.filter fun b => decide (¬ (evA (T z) b).t < (evA (T z) c).t) := Dm.lfilter l (p := fun z b => ¬ (evA (T z) b).t < (evA (T z) c).t) fun b => (measurableSet_lt (evA_t hT b) (evA_t hT c)).compl
      have := h0.comp fun l => (l.map fun b => b.u.dn).sum
      simpa only [S', decide_not] using this
theorem test6_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (c : Tol) (H : ℝ≥0∞) : MeasurableSet {z | test6 Pm c H (Q z) (R z)} := by
  unfold test6
  refine MeasurableSet.inter ?_ ?_
  · refine (hQ.lev Pm.B).set (p := fun J z => ∀ P ∈ (Finset.range (J + 1)).biUnion tilesAt, Bad Pm c.h (Q z) (R z) P → P.width (Q z) < (Q z).s ^ Pm.ζ) fun J => ?_
    simp only [← Finset.mem_toList (s := (Finset.range (J + 1)).biUnion tilesAt)]
    exact ms_forall_list _ fun P => ms_imp (bad_ms hT hQ h Pm c.h P) (measurableSet_lt (width_meas hQ P) (hQ.s.pow_const Pm.ζ))
  · simp only [Finset.sum_filter]
    exact measurableSet_le (all_sum hQ Pm.B (f := fun P z => if Bad Pm c.h (Q z) (R z) P then P.width (Q z) ^ 3 else 0) fun P => .ite (bad_ms hT hQ h Pm c.h P) ((width_meas hQ P).pow_const _) measurable_const)
      ((measurable_const.mul (hQ.s.pow_const _)).mul (TT_meas hQ Pm H))
theorem test7_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (c : Tol) (H : ℝ≥0∞) : MeasurableSet {z | test7 Pm c H (Q z) (R z)} := by
  unfold test7; simp only [Finset.sum_filter]
  refine measurableSet_le (all_sum hQ Pm.B (f := fun P z => if P.width (Q z) ≤ 3 * (Q z).s ^ Pm.ζ then P.width (Q z) * max 0 (KP (Q z) (R z) P - c.C * (Q z).s ^ (2 * Pm.σ) * P.width (Q z) ^ 2) else 0) fun P => ?_) ((measurable_const.mul (hQ.s.pow_const _)).mul (TT_meas hQ Pm H))
  exact .ite (measurableSet_le (width_meas hQ P) (measurable_const.mul (hQ.s.pow_const _))) ((width_meas hQ P).mul (measurable_const.max (((KP_dm hT hQ h P).comp fun n => (n : ℝ)).measb.sub ((measurable_const.mul (hQ.s.pow_const _)).mul ((width_meas hQ P).pow_const _))))) measurable_const

theorem adm_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (H : ℝ≥0∞) : MeasurableSet {z | Admitted Pm H (Q z) (R z)} :=
  (wf_ms hT hQ h).inter ((added_ms h).inter ((test1_ms hT hQ h H).inter ((test2_ms hT hQ h Pm _).inter ((test3_ms hT hQ h Pm).inter ((test4_ms hT hQ h Pm _ H).inter
    (ms_imp (scr_ms hQ Pm H).compl ((test5_ms hT hQ h Pm _ H).inter ((test6_ms hT hQ h Pm _ H).inter (test7_ms hT hQ h Pm _ H)))))))))
theorem pno5_ms (hT : Measurable T) (hQ : QM Q) (h : RM T R L) (Pm : Params) (H : ℝ≥0∞) : MeasurableSet {z | PassNo5 Pm H (Q z) (R z)} :=
  (test1_ms hT hQ h H).inter ((test2_ms hT hQ h Pm _).inter ((test3_ms hT hQ h Pm).inter ((test4_ms hT hQ h Pm _ H).inter
    (ms_imp (scr_ms hQ Pm H).compl ((test6_ms hT hQ h Pm _ H).inter (test7_ms hT hQ h Pm _ H))))))
#print axioms adm_ms
#print axioms pno5_ms
end FH.K
