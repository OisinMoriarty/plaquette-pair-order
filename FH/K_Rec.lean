/-
FH.K_Rec: the wall record that a history induces on a candidate, as a function of event times, side and shift: words, half-actions, caps have countably many combinatorial values
(`Dm`), the times are measurable. Then fluxes, tests and admission are measurable. No axioms, no `sorry`.
-/
import FH.K_Rk
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.K
open FH Classical
variable {Z : Type} [MeasurableSpace Z] {k : ℕ}

theorem Dm.measb {α : Type*} [MeasurableSpace α] {F : Z → α} (h : Dm F) : Measurable F := fun S _ => h.pre S

/-! ## Sorting -/
theorem Dm.sort {β : Type*} (l : List β) {r : Z → β → β → Bool} (h : ∀ a b, MeasurableSet {z | r z a b = true}) : Dm fun z => l.mergeSort (r z) := by
  have e : ∀ z, l.mergeSort (r z) = ((List.finRange l.length).mergeSort fun i j => r z (l.get i) (l.get j)).map l.get := fun z => by
    rw [List.map_mergeSort (s := r z) (fun _ _ _ _ => rfl)]; congr 1; exact (List.finRange_map_get l).symm
  simp only [e]
  have d : Dm fun z (i j : Fin l.length) => r z (l.get i) (l.get j) := .pi fun i => .pi fun j => by
    refine ⟨Set.to_countable _, fun b => ?_⟩
    cases b
    · have e : {z | r z (l.get i) (l.get j) = false} = {z | r z (l.get i) (l.get j) = true}ᶜ := by ext z; simp
      rw [e]; exact (h _ _).compl
    · exact h _ _
  exact d.comp fun q => ((List.finRange l.length).mergeSort q).map l.get

/-! ## Timed lists with symbolic times -/
abbrev ST (k : ℕ) := (ℝ ⊕ Fin k) × List Unit1 × Bool
def tv (ts : Fin k → ℝ) : ℝ ⊕ Fin k → ℝ | .inl t => t | .inr i => ts i
def evT (ts : Fin k → ℝ) (b : ST k) : Timed := ⟨tv ts b.1, b.2.1, b.2.2⟩
theorem tv_meas {T : Z → Fin k → ℝ} (hT : Measurable T) (b : ℝ ⊕ Fin k) : Measurable fun z => tv (T z) b := by
  cases b with
  | inl t => exact measurable_const
  | inr i => exact (measurable_pi_apply i).comp hT
theorem chron_map (ts : Fin k → ℝ) (l : List (ST k)) : chron (l.map (evT ts)) = (l.mergeSort fun a b => decide (tv ts a.1 ≤ tv ts b.1)).map (evT ts) := by
  unfold chron; rw [List.map_mergeSort]; intros; rfl
theorem sort_dm {T : Z → Fin k → ℝ} (hT : Measurable T) (l : List (ST k)) : Dm fun z => l.mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1) :=
  .sort l fun a b => by simpa using measurableSet_le (tv_meas hT a.1) (tv_meas hT b.1)
def runS (l : List (ST k)) (w : Word) : Option Word := run (l.map fun b => ⟨0, b.2.1, false⟩) w
theorem run_map (ts : Fin k → ℝ) (l : List (ST k)) : ∀ w, run (l.map (evT ts)) w = runS l w := by
  induction l with
  | nil => intro w; rfl
  | cons a l ih =>
    intro w; simp only [List.map_cons, run, runS, evT]
    cases runUnits a.2.1 w with
    | none => rfl
    | some v => exact ih v
theorem word_dm {T : Z → Fin k → ℝ} (hT : Measurable T) {t : Z → ℝ} (ht : Measurable t) (w : Word) {l : Z → List (ST k)} (hl : Dm l) :
    Dm fun z => wordAt w ((l z).map (evT (T z))) (t z) := by
  refine hl.bind (G := fun l z => wordAt w (l.map (evT (T z))) (t z)) fun l => ?_
  have e : ∀ z, wordAt w (l.map (evT (T z))) (t z) = (runS ((l.filter fun b => decide (tv (T z) b.1 ≤ t z)).mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1)) w).getD w := fun z => by
    unfold wordAt
    rw [List.filter_map, chron_map, run_map]; rfl
  simp only [e]
  have : Dm fun z => (l.filter fun b => decide (tv (T z) b.1 ≤ t z)).mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1) :=
    (Dm.lfilter l (p := fun z b => tv (T z) b.1 ≤ t z) fun b => measurableSet_le (tv_meas hT b.1) ht).bind (G := fun l z => l.mergeSort fun a b => decide (tv (T z) a.1 ≤ tv (T z) b.1)) fun l => sort_dm hT l
  exact this.comp fun l => (runS l w).getD w
/-- symbolic form of the list of all actions -/
def symA (pres : List Timed) (ev : Fin k → FreeEvent) : List (ST k) := pres.map (fun a => (.inl a.t, a.us, a.pin)) ++ (List.finRange k).map fun i => (.inr i, (ev i).units, (ev i).isPin)
theorem symA_map (pres : List Timed) (ev : Fin k → FreeEvent) (ts : Fin k → ℝ) : (symA pres ev).map (evT ts) = pres ++ List.ofFn fun i => ⟨ts i, (ev i).units, (ev i).isPin⟩ := by
  unfold symA
  rw [List.map_append, List.map_map, List.map_map, List.ofFn_eq_map]
  congr 1
  conv_rhs => rw [← List.map_id pres]
  rfl
theorem allActs_eq (pres : List Timed) (ev : Fin k → FreeEvent) (ts : Fin k → ℝ) :
    allActs pres ts ev = ((symA pres ev).mergeSort fun a b => decide (tv ts a.1 ≤ tv ts b.1)).map (evT ts) := by
  unfold allActs; rw [← symA_map, chron_map]
theorem hword_dm {T : Z → Fin k → ℝ} (hT : Measurable T) {t : Z → ℝ} (ht : Measurable t) (Qo lam G) (ev : Fin k → FreeEvent) :
    Dm fun z => MHist.word ⟨Qo, lam, G, ⟨k, T z, ev⟩, false⟩ (t z) := by
  unfold MHist.word
  simp only [allActs_eq]
  exact word_dm hT ht _ (sort_dm hT (symA (presG Qo lam G) ev))

/-! ## Symbolic wall actions -/
abbrev SA (k : ℕ) := (Fin k × Unit1 × Face × Site × Kind) ⊕ Action
def evA (ts : Fin k → ℝ) : SA k → Action
  | .inl (i, u, f, x, κ) => ⟨ts i, u, f, faceFoot f x (ts i), κ⟩
  | .inr a => a
def SA.u : SA k → Unit1 | .inl q => q.2.1 | .inr a => a.u
def SA.f : SA k → Face | .inl q => q.2.2.1 | .inr a => a.f
def SA.kd : SA k → Kind | .inl q => q.2.2.2.2 | .inr a => a.kind
@[simp] theorem evA_u (ts : Fin k → ℝ) (b : SA k) : (evA ts b).u = b.u := by cases b <;> rfl
@[simp] theorem evA_f (ts : Fin k → ℝ) (b : SA k) : (evA ts b).f = b.f := by cases b <;> rfl
@[simp] theorem evA_kd (ts : Fin k → ℝ) (b : SA k) : (evA ts b).kind = b.kd := by cases b <;> rfl
theorem faceFoot_meas (f : Face) (x : Site) {t : Z → ℝ} (ht : Measurable t) : Measurable fun z => faceFoot f x (t z) := by
  cases f <;> simp only [faceFoot] <;> first | exact measurable_const | exact measurable_const.prodMk ht
theorem evA_t {T : Z → Fin k → ℝ} (hT : Measurable T) (b : SA k) : Measurable fun z => (evA (T z) b).t := by
  cases b with
  | inl q => exact (measurable_pi_apply q.1).comp hT
  | inr a => exact measurable_const (a := a.t)
theorem evA_foot {T : Z → Fin k → ℝ} (hT : Measurable T) (b : SA k) : Measurable fun z => (evA (T z) b).foot := by
  cases b with
  | inl q => exact faceFoot_meas _ _ ((measurable_pi_apply q.1).comp hT)
  | inr a => exact measurable_const (a := a.foot)
def symH (Q' : Box) (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) : List (SA k) :=
  (List.finRange k).flatMap fun i =>
    match ev i with
    | .move x h a b a' b' =>
      if Q'.t0 < ts i ∧ ts i < Q'.t1 then
        if x ∈ Q'.sites ∧ nbr x h ∉ Q'.sites then [.inl (i, ⟨x, a, a'⟩, if h then Face.x1hi else Face.x2hi, x, .half)]
        else if x ∉ Q'.sites ∧ nbr x h ∈ Q'.sites then [.inl (i, ⟨nbr x h, b, b'⟩, if h then Face.x1lo else Face.x2lo, nbr x h, .half)]
        else []
      else []
    | .pin .. => []
theorem halves_eq (Q' : Box) (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) : halves Q' ⟨k, ts, ev⟩ = (symH Q' ts ev).map (evA ts) := by
  unfold halves symH
  rw [List.map_flatMap]
  refine List.flatMap_congr fun i _ => ?_
  simp only
  cases ev i with
  | pin x a a' => rfl
  | move x h a b a' b' => simp only; split_ifs <;> rfl
variable {Q : Z → Box}
theorem symH_dm (hQ : QM Q) {T : Z → Fin k → ℝ} (hT : Measurable T) (ev : Fin k → FreeEvent) : Dm fun z => symH (Q z) (T z) ev := by
  unfold symH
  refine Dm.flatMap _ fun i => ?_
  have mi : Measurable fun z => T z i := (measurable_pi_apply i).comp hT
  have ms : ∀ x : Site, MeasurableSet {z | x ∈ (Q z).sites} := fun x => hQ.sites.pre {S | x ∈ S}
  cases ev i with
  | pin x a a' => exact .const _
  | move x h a b a' b' =>
    simp only
    exact .ite ((measurableSet_lt hQ.t0 mi).inter (measurableSet_lt mi hQ.t1)) (.ite ((ms x).inter (ms _).compl) (.const _) (.ite ((ms x).compl.inter (ms _)) (.const _) (.const _))) (.const _)

/-! ## Caps, for a rule with measurable ranks -/
/-- measurable ranks along every measurable family of boxes -/
def RkM (rk : RankRule) : Prop := ∀ {Z : Type} [MeasurableSpace Z] {Q : Z → Box}, QM Q → ∀ (G : Graph) (e : Fin G.E), Dm fun z => rk (Q z) G e
theorem rkK_M (g0 : ℕ) : RkM (W.rkF (rkK g0)) := fun hQ G e => hQ.rank g0 (W.toB G) e
theorem QM.inF (h : QM Q) (v : Node) : MeasurableSet {z | v.In (Q z)} :=
  (h.sites.pre {S | v.site ∈ S}).inter ((measurableSet_lt h.t0 measurable_const).inter (measurableSet_lt measurable_const h.t1))
theorem QM.crF (h : QM Q) (G : Graph) (e : Fin G.E) : MeasurableSet {z | Crossing (Q z) G e} := by
  have := ((Dm.prop (h.inF (G.node (G.edge e).tl))).pair (Dm.prop (h.inF (G.node (G.edge e).hd)))).pre {q | ¬ (q.1 ↔ q.2)}
  exact this
theorem QM.base (h : QM Q) (v : Node) : Dm fun z => baseOf (Q z) v := by
  unfold baseOf
  cases v.base? with
  | some j => exact .const _
  | none =>
    simp only
    refine .ite (h.ph.pre {p | p.rev = true}) (.ite ?_ (.const _) (.const _)) (.ite ?_ (.const _) (.const _)) <;>
    exact (measurableSet_lt h.t0 measurable_const).inter (measurableSet_lt measurable_const h.t1)
theorem QM.foF (h : QM Q) (v : Node) : Dm fun z => FH.faceOut (Q z) v := by
  unfold FH.faceOut
  exact .ite (h.i.pre {q | v.site.1 < q.1}) (.const _) (.ite (h.i.pre {q | q.1 + q.2.2.1 ≤ v.site.1}) (.const _) (.ite (h.i.pre {q | v.site.2 < q.2.1}) (.const _)
    (.ite (h.i.pre {q | q.2.1 + q.2.2.2.1 ≤ v.site.2}) (.const _) (.ite (measurableSet_le measurable_const h.t0) (.const _) (.const _)))))
theorem caps_dm {rk : RankRule} (hrk : RkM rk) (hQ : QM Q) (G : Graph) : Dm fun z => capsOf rk (Q z) G := by
  unfold capsOf
  refine (Dm.lfilter (List.finRange G.E) (p := fun z e => Crossing (Q z) G e) (hQ.crF G)).bind (G := fun l z => l.map (capOf rk (Q z) G)) fun l => Dm.list l fun e => ?_
  have hin : Dm fun z => (G.node (G.edge e).hd).In (Q z) := .prop (hQ.inF _)
  let vi : Prop → Node := fun q => if q then G.node (G.edge e).hd else G.node (G.edge e).tl
  let vo : Prop → Node := fun q => if q then G.node (G.edge e).tl else G.node (G.edge e).hd
  have b1 : Dm fun z => baseOf (Q z) (vi ((G.node (G.edge e).hd).In (Q z))) := hin.bind (G := fun q z => baseOf (Q z) (vi q)) fun q => hQ.base _
  have b2 : Dm fun z => faceOut (Q z) (vo ((G.node (G.edge e).hd).In (Q z))) := hin.bind (G := fun q z => faceOut (Q z) (vo q)) fun q => hQ.foF _
  have := ((hin.pair b1).pair (b2.pair (hrk hQ G e))).pair (hQ.ph.pair hQ.ms)
  exact this.comp fun q => 
    let l := capLetters q.2.1.rev (if q.1.1.1 then (G.edge e).ne else -(G.edge e).ne) (G.edge e).pe
    let t : ℝ := q.1.1.2 + (if q.2.1.rev then -1 else 1) * (η * q.1.2.2 / (2 * (q.2.2 + 1)))
    (⟨t, ⟨(vi q.1.1.1).site, l.1, l.2⟩, q.1.2.1, faceFoot q.1.2.1 (vi q.1.1.1).site t, .cap⟩ : Action)

/-- a measurable family of records -/
structure RM (T : Z → Fin k → ℝ) (R : Z → Record) (L : Z → List (SA k)) : Prop where
  lo : Dm fun z => (R z).wlo
  hi : Dm fun z => (R z).whi
  sy : Dm L
  acts : ∀ z, (R z).acts = (L z).map (evA (T z))
theorem cand_RM {rk : RankRule} (hrk : RkM rk) (hQ : QM Q) {T : Z → Fin k → ℝ} (hT : Measurable T) (Qo lam G) (ev : Fin k → FreeEvent) :
    ∃ L, RM T (fun z => candRec rk ⟨Qo, lam, G, ⟨k, T z, ev⟩, false⟩ (Q z)) L :=
  ⟨fun z => symH (Q z) (T z) ev ++ (capsOf rk (Q z) G).map .inr, hword_dm hT hQ.t0 _ _ _ _, hword_dm hT hQ.t1 _ _ _ _,
    (symH_dm hQ hT ev).map2 ((caps_dm hrk hQ G).comp fun l => l.map .inr) (· ++ ·), fun z => by
      simp only [candRec, List.map_append, List.map_map, halves_eq]
      congr 1
      conv_lhs => rw [← List.map_id (capsOf rk (Q z) G)]
      rfl⟩
/-- the candidate is a measurable family -/
theorem cand_QM {κ : Type} [MeasurableSpace κ] (ph : Phase) (x : V3) : QM fun z : κ × ℝ × V3 => cand ph x z.2.1 z.2.2 := by
  have mu : Measurable fun z : κ × ℝ × V3 => z.2.1 := measurable_fst.comp measurable_snd
  have mv : Measurable fun z : κ × ℝ × V3 => z.2.2 := measurable_snd.comp measurable_snd
  have mL : Dm fun z : κ × ℝ × V3 => Lof z.2.1 := by
    have : Dm fun z : κ × ℝ × V3 => ⌊z.2.1 / b₀ + 1 / 2⌋₊ := .of_countable (Nat.floor_mono.measurable.comp ((mu.div_const _).add_const _))
    exact this.comp fun n => b₀ * n
  have mr : ∀ (o : ℤ) (up : Bool) {y : κ × ℝ × V3 → ℝ}, Measurable y → Dm fun z => rndR o up (y z) := fun o up y hy => by
    unfold rndR
    cases up
    · have : Dm fun z => ⌊(y z - o) / b₀⌋ := .of_countable (Int.floor_mono.measurable.comp ((hy.sub_const _).div_const _))
      simpa using this.comp fun n => o + b₀ * n
    · have : Dm fun z => ⌈(y z - o) / b₀⌉ := .of_countable (Int.ceil_mono.measurable.comp ((hy.sub_const _).div_const _))
      simpa using this.comp fun n => o + b₀ * n
  have mL' : Measurable fun z : κ × ℝ × V3 => (Lof z.2.1 : ℝ) / 2 := (mL.comp fun n => (n : ℝ) / 2).measb
  have t0 : Measurable fun z : κ × ℝ × V3 => (cand ph x z.2.1 z.2.2).t0 := (measurable_const.add (measurable_snd.comp (measurable_snd.comp mv))).sub (mu.div_const _)
  have ln : Measurable fun z : κ × ℝ × V3 => (cand ph x z.2.1 z.2.2).len := Measurable.ite (measurableSet_lt measurable_const mu) mu measurable_const
  refine ⟨?_, t0, t0.add ln, mu, ln⟩
  exact ((mr ph.o.1 ph.up1 ((measurable_const.add (measurable_fst.comp mv)).sub mL')).pair ((mr ph.o.2 ph.up2 ((measurable_const.add (measurable_fst.comp (measurable_snd.comp mv))).sub mL')).pair
    mL)).comp fun q => (q.1, q.2.1, q.2.2, q.2.2, ph)
#print axioms cand_RM
#print axioms cand_QM
end FH.K
