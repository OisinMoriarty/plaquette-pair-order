/-
FH.B_Count: Lemma B.5 (l. 697) for the kernels of FH.B_Defs. Item 1 for the MARKED kernel `Z_G` and the link with `m_Q` of the
record; item 2 = (B12) for both. 
-/
import FH.B_Graph
open MeasureTheory
open scoped ENNReal
namespace FH.B
open FH FH.Fin Letter

/-! ## Sums of edge terms over the nodes of a box -/

/-- **Exchange of sums**: summing `(in - out)·φ` over the nodes in `Q` gives the full edges with both ends and the crossing
edges with their inner end (proof of B.5, "Summing the edge terms over the nodes in Q"). -/
theorem sum_nodes {A : Type*} [AddCommGroup A] {R : Node → Prop} {G : Graph} (hG : GraphOk R G) (Q : Box)
    (φ ψ : ℕ → NodeId → A) :
    ∑ v ∈ G.nodesIn Q, ∑ e ∈ G.E, ((if G.hd e = v then φ e v else 0) + if G.tl e = v then ψ e v else 0) =
    ∑ e ∈ G.full Q, (φ e (G.hd e) + ψ e (G.tl e)) +
      ∑ e ∈ G.crossing Q, (if G.innerB Q e then φ e (G.hd e) else ψ e (G.tl e)) := by
  classical
  rw [Finset.sum_comm]
  have h1 : ∀ e ∈ G.E, ∑ v ∈ G.nodesIn Q, ((if G.hd e = v then φ e v else 0) + if G.tl e = v then ψ e v else 0) =
      (if (G.node (G.hd e)).In Q then φ e (G.hd e) else 0) + if (G.node (G.tl e)).In Q then ψ e (G.tl e) else 0 := by
    intro e he
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp only [Graph.nodesIn, Finset.mem_filter, (hG.ends e he).1, (hG.ends e he).2, true_and]
  rw [Finset.sum_congr rfl h1, Graph.full, Graph.crossing, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hB : ∀ b, G.Inner Q e b ↔ (G.node (G.end_ e b)).In Q ∧ ¬ (G.node (G.end_ e (!b))).In Q := fun b => Iff.rfl
  have t1 : G.Inner Q e true ↔ (G.node (G.hd e)).In Q ∧ ¬ (G.node (G.tl e)).In Q := hB true
  have t2 : G.Inner Q e false ↔ (G.node (G.tl e)).In Q ∧ ¬ (G.node (G.hd e)).In Q := hB false
  simp only [Graph.Full, Graph.Crossing, Graph.innerB, t1, t2]
  by_cases a : (G.node (G.hd e)).In Q <;> by_cases b : (G.node (G.tl e)).In Q <;> simp [a, b]

/-! ## Item 1 -/

theorem nodesIn_spec {G : Graph} {Q : Box} {v : NodeId} (h : v ∈ G.nodesIn Q) : v ∈ G.V ∧ (G.node v).In Q := by
  classical
  exact Finset.mem_filter.1 h

/-- increments of the actions of the nodes in `Q`: sources, plus the crossing edges at their inner ends; parity likewise -/
theorem node_sums {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {Q : Box} (hR : ∀ v : Node, v.In Q → R v) :
    ∑ v ∈ G.nodesIn Q, (G.node v).dn = G.sSrc Q + ∑ e ∈ G.crossing Q, G.sne Q e ∧
    ∑ v ∈ G.nodesIn Q, (G.node v).dpar = ∑ e ∈ G.crossing Q, G.pe e := by
  have hL : ∀ v ∈ G.nodesIn Q, G.Local v := fun v hv => hG.rule v (nodesIn_spec hv).1 (hR _ (nodesIn_spec hv).2)
  constructor
  · have h1 := sum_nodes hG Q (fun e _ => G.ne e) (fun e _ => -G.ne e)
    have h2 : ∑ v ∈ G.nodesIn Q, G.inflow v = ∑ e ∈ G.crossing Q, G.sne Q e := by
      unfold Graph.inflow
      simp only [add_neg_cancel, Finset.sum_const_zero, zero_add] at h1
      rw [← show ∑ e ∈ G.crossing Q, (if G.innerB Q e then G.ne e else -G.ne e) = ∑ e ∈ G.crossing Q, G.sne Q e from rfl, ← h1]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun e _ => ?_
      by_cases h : G.tl e = v <;> simp [h, sub_eq_add_neg]
    rw [← h2, Graph.sSrc, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v hv => by rw [(hL v hv).1]; ring
  · have h1 := sum_nodes hG Q (fun e _ => G.pe e) (fun e _ => G.pe e)
    have h3 : ∀ x : ZMod 2, x + x = 0 := by decide
    simp only [h3, Finset.sum_const_zero, zero_add, ite_self] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun v hv => (hL v hv).2.symm

theorem sum_filterMap_toList {A : Type*} [AddCommMonoid A] (s : Finset NodeId) (nd : NodeId → Node) (F : Timed → A)
    (f : Node → A) (h1 : ∀ v t, v.timed? = some t → F t = f v) (h2 : ∀ v : Node, v.timed? = none → f v = 0) :
    ((s.toList.filterMap fun v => (nd v).timed?).map F).sum = ∑ v ∈ s, f (nd v) := by
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => rfl
  | cons a l ih =>
    cases h : (nd a).timed? with
    | none => rw [List.filterMap_cons_none (f := fun v => (nd v).timed?) h, ih, List.map_cons, List.sum_cons, h2 _ h, zero_add]
    | some t => rw [List.filterMap_cons_some (f := fun v => (nd v).timed?) h, List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, h1 _ _ h]

/-- increments and parity of all prescribed actions of `Z_G` -/
theorem presG_sums {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {Q : Box} (hR : ∀ v : Node, v.In Q → R v) (lam : Record) :
    listDn (presG Q lam G) = sumDn (lam.acts.filter fun a => a.kind = .half) + G.sSrc Q + ∑ e ∈ G.crossing Q, G.sne Q e ∧
    listPar (presG Q lam G) = ((lam.acts.filter fun a => a.kind = .half).map fun a => a.u.dpar).sum +
      ∑ e ∈ G.crossing Q, G.pe e := by
  have hn := node_sums hG hR
  unfold presG
  rw [listDn_append, listPar_append]
  constructor
  · rw [add_assoc, ← hn.1]
    congr 1
    · simp [listDn, sumDn, unitsDn, Function.comp_def]
    · unfold listDn
      refine sum_filterMap_toList _ _ _ Node.dn ?_ ?_
      · intro v t h; cases v with
        | station => simp [Node.timed?] at h
        | phys x u a a' s c => simp only [Node.timed?, Option.some.injEq] at h; subst h; simp [unitsDn, Unit1.dn, Node.dn]
      · intro v h; cases v with
        | station => rfl
        | phys => simp [Node.timed?] at h
  · rw [← hn.2]
    congr 1
    · simp [listPar, unitsPar, Function.comp_def]
    · unfold listPar
      refine sum_filterMap_toList _ _ _ Node.dpar ?_ ?_
      · intro v t h; cases v with
        | station => simp [Node.timed?] at h
        | phys x u a a' s c => simp only [Node.timed?, Option.some.injEq] at h; subst h; simp [unitsPar, Unit1.dpar, Node.dpar]
      · intro v h; cases v with
        | station => rfl
        | phys => simp [Node.timed?] at h

theorem presG_sites {G : Graph} {Q : Box} {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) :
    ∀ a ∈ presG Q lam G, ∀ u ∈ a.us, u.x ∈ Q.sites := by
  intro a ha u hu
  unfold presG at ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    rw [List.mem_singleton.1 hu]; exact hs b (List.mem_filter.1 hb).1
  · obtain ⟨v, hv, h1⟩ := List.mem_filterMap.1 h
    have h2 := (nodesIn_spec (Finset.mem_toList.1 hv)).2.1
    cases h3 : G.node v with
    | station => rw [h3] at h1; simp [Node.timed?] at h1
    | phys x t c c' s o =>
      rw [h3] at h1 h2; simp only [Node.timed?, Option.some.injEq] at h1; subst h1
      rw [List.mem_singleton.1 hu]; exact h2

/-- The proposed caps carry the increments `±n_e`, so `m_Q` of the record (B11) is the count change not explained by
half-actions and crossing edges. -/
theorem netCount_caps {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {Q : Box} {rk : RankRule} {lam : Record}
    (hc : CapsMatch rk Q G lam) :
    netCount Q lam = count Q.sites lam.whi - count Q.sites lam.wlo - sumDn (lam.acts.filter fun a => a.kind = .half) -
      ∑ e ∈ G.crossing Q, G.sne Q e ∧
    netParity Q lam = parity Q.sites lam.whi - parity Q.sites lam.wlo -
      ((lam.acts.filter fun a => a.kind = .half).map fun a => a.u.dpar).sum - ∑ e ∈ G.crossing Q, G.pe e := by
  have split : ∀ {A : Type} [AddCommGroup A] (F : Action → A) (l : List Action), (l.filter fun a => a.kind = .added) = [] →
      (l.map F).sum = ((l.filter fun a => a.kind = .half).map F).sum + ((l.filter fun a => a.kind = .cap).map F).sum := by
    intro A _ F l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro h
      cases hk : a.kind <;> simp only [List.filter_cons, hk, decide_true, if_true, reduceCtorEq, decide_false,
        Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] at h ⊢
      · rw [ih h]; abel
      · rw [ih h]; abel
  have caps : ∀ {A : Type} [AddCommGroup A] (F : Action → A) (f : ℕ → A),
      (∀ e ∈ G.crossing Q, F (G.capAct Q e (rk Q G e)) = f e) → (lam.caps.map F).sum = ∑ e ∈ G.crossing Q, f e := by
    intro A _ F f h
    rw [(hc.2.map F).sum_eq, capsOf, List.map_map, ← Finset.sum_map_toList]
    have hp : ((G.crossing Q).sort (· ≤ ·)).Perm (G.crossing Q).toList :=
      (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (Finset.nodup_toList _)).2 fun a => by simp
    rw [← (hp.map f).sum_eq]
    congr 1
    exact List.map_congr_left fun e he => h e ((Finset.mem_sort _).1 he)
  have spec : ∀ e ∈ G.crossing Q, _ := fun e he => capLetters_spec Q.ph.rev (G.sne Q e) (G.pe e) (by
    have := hG.lab e (innerB_spec he).1
    unfold Graph.sne; split <;> omega)
  constructor
  · unfold netCount sumDn
    rw [split _ _ hc.1, show (lam.acts.filter fun a => a.kind = .cap) = lam.caps from rfl,
      caps (fun a => a.u.dn) (G.sne Q) fun e he => (spec e he).1]
    ring
  · unfold netParity
    rw [split _ _ hc.1, show (lam.acts.filter fun a => a.kind = .cap) = lam.caps from rfl,
      caps (fun a => a.u.dpar) G.pe fun e he => (spec e he).2]
    ring

theorem pin_abs {a a' : Letter} (h : pinMove a a' = true) : |a'.n - a.n| = 1 := by
  revert h; cases a <;> cases a' <;> decide

/-- `M`: pins inside, free and prescribed -/
def nPin {n : ℕ} (ev : Fin n → FreeEvent) : ℕ := (Finset.univ.filter fun i => (ev i).isPin = true).card

/-- **Lemma B.5(1) for the marked kernel**, history by history: in every history of nonzero weight of `Z_G` the signs of the free
pins and the sources in `Q` add up to `m_Q`; so `M ≥ |m_Q|`; the parity of `λ` is even. Loose edges are allowed. -/
theorem B_5_1_marked {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {R : Node → Prop} {G : Graph} (hG : GraphOk R G)
    {Q : Box} (hR : ∀ v : Node, v.In Q → R v) {rk : RankRule} {lam : Record} (hc : CapsMatch rk Q G lam)
    (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (h : weight P g b Φ Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0) :
    ∑ i, pinSign (ev i) + G.sSrc Q = netCount Q lam ∧
    |netCount Q lam| ≤ ((nPin ev + G.nSrc Q : ℕ) : ℤ) ∧ netParity Q lam = 0 := by
  classical
  have h1 := history_count (presG_sites hs) h
  have h2 := presG_sums hG hR lam
  have h3 := netCount_caps hG hc
  rw [h2.1, h2.2] at h1
  have e1 : ∑ i, pinSign (ev i) + G.sSrc Q = netCount Q lam := by rw [h3.1]; linarith [h1.1]
  refine ⟨e1, ?_, by rw [h3.2, h1.2]; ring⟩
  rw [← e1]
  refine (abs_add_le _ _).trans ?_
  push_cast
  refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
  · unfold nPin; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => (free_units _ ((weight_ne h).1 i)).2.2.2
  · unfold Graph.nSrc; rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun v hv => ?_
    have := hG.src v (nodesIn_spec hv).1
    cases h4 : G.node v with
    | station => simp [Node.src]
    | phys x u a a' s c =>
      rcases this _ _ _ _ _ _ h4 with h5 | h5 | h5 <;> simp [Node.src, h5]

theorem kernelF_ne {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed}
    {f : FreeList → ℝ≥0∞} (h : kernelF P g b Φ Q w w' pres f ≠ 0) :
    ∃ (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ), weight P g b Φ Q w w' pres ts ev ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  exact h (by simp [kernelF, hcon])

/-- **B.5(1)**, kernel form: `Z_G ≠ 0` forces even parity, and `m_Q = 0` at `g = 0`. -/
theorem B_5_1_kernel {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtB} {R : Node → Prop} {G : Graph}
    (hG : GraphOk R G) {Q : Box} (hR : ∀ v : Node, v.In Q → R v) {rk : RankRule} {lam : Record} (hc : CapsMatch rk Q G lam)
    (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {f : FreeList → ℝ≥0∞} (h : ZG P g b Φ ext Q lam G f ≠ 0) :
    netParity Q lam = 0 ∧ (g = 0 → netCount Q lam = 0) := by
  unfold ZG at h
  obtain ⟨n, ev, ts, hw⟩ := kernelF_ne (right_ne_zero_of_mul h)
  obtain ⟨h1, _, h3⟩ := B_5_1_marked hG hR hc hs hw
  refine ⟨h3, ?_⟩
  rintro rfl
  have a1 : ∑ i, pinSign (ev i) = 0 := Finset.sum_eq_zero fun i _ => by
    have h4 := (weight_ne hw).2.2 i
    cases hev : ev i with
    | move => rfl
    | pin => rw [hev] at h4; simp [amplitude] at h4
  have a2 : G.sSrc Q = 0 := by
    classical
    have : G.nSrc Q = 0 := by
      by_contra hne; exact left_ne_zero_of_mul h (by rw [zero_pow hne]; simp)
    unfold Graph.nSrc at this
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
    exact Finset.sum_eq_zero fun v hv => by simpa using this hv
  rw [← h1, a1, a2, add_zero]

#print axioms B_5_1_marked
#print axioms B_5_1_kernel
end FH.B
