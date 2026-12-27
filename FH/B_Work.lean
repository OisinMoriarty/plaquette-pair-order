/-
FH.B_Work: Lemma B.5(2) = (B12) (l. 699) for both kernels, history by history. 
`φ` is a function of site and time, `dφ` its time derivative; the only use of "Lipschitz" is `∫_s^{t₊} dφ = φ(t₊) - φ(s)`.
-/
import FH.B_Count
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.B
open FH FH.Fin Letter

/-- `φ(x,·)` is absolutely continuous on `[t₀,t₁]` with derivative `dφ(x,·)`; true for Lipschitz `φ`. -/
def ACOn (Q : Box) (φ dφ : Site → ℝ → ℝ) : Prop := ∀ x ∈ Q.sites, IntervalIntegrable (dφ x) volume Q.t0 Q.t1 ∧
  ∀ s ∈ Set.Icc Q.t0 Q.t1, ∫ t in s..Q.t1, dφ x t = φ x Q.t1 - φ x s

/-- count change at one site made by an action -/
def siteDn (x : Site) (a : Timed) : ℤ := (a.us.map fun u => if u.x = x then u.dn else 0).sum

theorem app_site {u : Unit1} {w v : Word} (h : u.app w = some v) (x : Site) :
    (v x).n = (w x).n + if u.x = x then u.dn else 0 := by
  unfold Unit1.app at h
  split at h
  · next hu =>
    obtain rfl := (Option.some.injEq _ _).mp h
    by_cases hx : u.x = x
    · subst hx; simp [Unit1.dn, hu]
    · rw [Function.update_of_ne (Ne.symm hx), if_neg hx, add_zero]
  · exact absurd h (by simp)

theorem runUnits_site (x : Site) : ∀ (us : List Unit1) (w v : Word), runUnits us w = some v →
    (v x).n = (w x).n + (us.map fun u => if u.x = x then u.dn else 0).sum
  | [], w, v, h => by obtain rfl := (Option.some.injEq _ _).mp h; simp
  | u :: us, w, v, h => by
    simp only [runUnits, Option.bind_eq_some_iff] at h
    obtain ⟨w', h1, h2⟩ := h
    rw [runUnits_site x us w' v h2, app_site h1 x, List.map_cons, List.sum_cons]; ring

theorem run_site (x : Site) : ∀ (l : List Timed) (w v : Word), run l w = some v →
    (v x).n = (w x).n + (l.map (siteDn x)).sum
  | [], w, v, h => by obtain rfl := (Option.some.injEq _ _).mp h; simp
  | a :: l, w, v, h => by
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨w', h1, h2⟩ := h
    rw [run_site x l w' v h2, runUnits_site x _ _ _ h1, List.map_cons, List.sum_cons]; simp only [siteDn]; ring

/-- occupation of a site at time `t` along a history given by a chronological list -/
theorem wordAt_site {l : List Timed} (hl : l.Pairwise fun a b => a.t ≤ b.t) {w v : Word} (h : run l w = some v) (x : Site)
    (t : ℝ) : ((wordAt w l t) x).n = (w x).n + (l.map fun a => if a.t ≤ t then siteDn x a else 0).sum := by
  have h1 : chron (l.filter fun a => decide (a.t ≤ t)) = l.filter fun a => decide (a.t ≤ t) :=
    List.mergeSort_of_sorted ((hl.filter _).imp fun h => by simpa using h)
  have h2 := sorted_split t l hl
  rw [h2, run_append, Option.bind_eq_some_iff] at h
  obtain ⟨w', h3, _⟩ := h
  unfold wordAt
  rw [h1, h3, Option.getD_some, run_site x _ _ _ h3]
  congr 1
  exact sum_filter_list l (fun a => a.t ≤ t) (siteDn x)

/-- `∑_{actions}∑_{units} Δn·φ` -/
def work (φ : Site → ℝ → ℝ) (l : List Timed) : ℝ := (l.map fun a => (a.us.map fun u => (u.dn : ℝ) * φ u.x a.t).sum).sum

theorem work_append (φ : Site → ℝ → ℝ) (l l' : List Timed) : work φ (l ++ l') = work φ l + work φ l' := by simp [work]
theorem work_perm (φ : Site → ℝ → ℝ) {l l' : List Timed} (h : l.Perm l') : work φ l = work φ l' := (h.map _).sum_eq

theorem sum_site_work (R : Finset Site) (φ : Site → ℝ → ℝ) (l : List Timed) (h : ∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ R) :
    ∑ x ∈ R, (l.map fun a => (siteDn x a : ℝ) * φ x a.t).sum = work φ l := by
  unfold work
  rw [← sum_list_comm]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  have : ∀ us : List Unit1, (∀ u ∈ us, u.x ∈ R) →
      ∑ x ∈ R, (((us.map fun u => if u.x = x then u.dn else 0).sum : ℤ) : ℝ) * φ x a.t =
        (us.map fun u => (u.dn : ℝ) * φ u.x a.t).sum := by
    intro us
    induction us with
    | nil => intro _; simp
    | cons u us ih =>
      intro hu
      simp only [List.map_cons, List.sum_cons, Int.cast_add, add_mul, Finset.sum_add_distrib]
      rw [ih fun x hx => hu x (by simp [hx])]
      congr 1
      rw [Finset.sum_eq_single_of_mem u.x (hu u (by simp))]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
  exact this a.us (h a ha)

/-- the time integral of a step function against `dφ` -/
theorem step_integral {t₀ t₁ : ℝ} {f df : ℝ → ℝ} (h0 : t₀ ≤ t₁) (hi : IntervalIntegrable df volume t₀ t₁)
    (hf : ∀ s ∈ Set.Icc t₀ t₁, ∫ t in s..t₁, df t = f t₁ - f s) (c : ℝ) (s : Timed → ℝ) :
    ∀ l : List Timed, (∀ a ∈ l, t₀ ≤ a.t ∧ a.t ≤ t₁) →
      IntervalIntegrable (fun t => (c + (l.map fun a => if a.t ≤ t then s a else 0).sum) * df t) volume t₀ t₁ ∧
      ∫ t in t₀..t₁, (c + (l.map fun a => if a.t ≤ t then s a else 0).sum) * df t =
        c * (f t₁ - f t₀) + (l.map fun a => s a * (f t₁ - f a.t)).sum
  | [], _ => by
    simp only [List.map_nil, List.sum_nil, add_zero]
    exact ⟨hi.const_mul c, by rw [intervalIntegral.integral_const_mul, hf t₀ ⟨le_refl _, h0⟩]⟩
  | a :: l, h => by
    obtain ⟨i1, i2⟩ := step_integral h0 hi hf c s l fun b hb => h b (by simp [hb])
    obtain ⟨a0, a1⟩ := h a (by simp)
    have hsub0 : IntervalIntegrable df volume t₀ a.t := hi.mono_set (by
      rw [Set.uIcc_of_le a0, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc_right a1)
    have hsub1 : IntervalIntegrable df volume a.t t₁ := hi.mono_set (by
      rw [Set.uIcc_of_le a1, Set.uIcc_of_le h0]; exact Set.Icc_subset_Icc_left a0)
    have z : ∀ᵐ t ∂volume, t ∈ Set.uIoc t₀ a.t → (0 : ℝ) = (if a.t ≤ t then s a else 0) * df t := by
      have : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ a.t := by simp [ae_iff]
      filter_upwards [this] with t ht hm
      rw [Set.uIoc_of_le a0] at hm
      rw [if_neg (not_le.2 (lt_of_le_of_ne hm.2 ht)), zero_mul]
    have o : Set.EqOn (fun t => s a * df t) (fun t => (if a.t ≤ t then s a else 0) * df t) (Set.uIoc a.t t₁) := by
      intro t hm
      rw [Set.uIoc_of_le a1] at hm
      simp only; rw [if_pos hm.1.le]
    have j0 : IntervalIntegrable (fun t => (if a.t ≤ t then s a else 0) * df t) volume t₀ a.t := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]; exact z
    have j1 : IntervalIntegrable (fun t => (if a.t ≤ t then s a else 0) * df t) volume a.t t₁ := by
      refine (hsub1.const_mul (s a)).congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact Filter.Eventually.of_forall fun t ht => o ht
    have k0 : ∫ t in t₀..a.t, (if a.t ≤ t then s a else 0) * df t = 0 := by
      rw [← intervalIntegral.integral_congr_ae z]; simp
    have k1 : ∫ t in a.t..t₁, (if a.t ≤ t then s a else 0) * df t = s a * (f t₁ - f a.t) := by
      rw [← hf a.t ⟨a0, a1⟩, ← intervalIntegral.integral_const_mul]
      exact (intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => o ht)).symm
    have e : (fun t => (c + ((a :: l).map fun a => if a.t ≤ t then s a else 0).sum) * df t) =
        fun t => (if a.t ≤ t then s a else 0) * df t + (c + (l.map fun a => if a.t ≤ t then s a else 0).sum) * df t := by
      funext t; rw [List.map_cons, List.sum_cons]; ring
    rw [e]
    refine ⟨(j0.trans j1).add i1, ?_⟩
    rw [intervalIntegral.integral_add (j0.trans j1) i1, ← intervalIntegral.integral_add_adjacent_intervals j0 j1, k0, k1, i2,
      List.map_cons, List.sum_cons]
    ring

/-- **Integration by parts along a path**, first line of the proof of B.5. -/
theorem path_parts {Q : Box} {φ dφ : Site → ℝ → ℝ} (hφ : ACOn Q φ dφ) (ν : ℝ) {l : List Timed}
    (hl : l.Pairwise fun a b => a.t ≤ b.t) {w v : Word} (h : run l w = some v)
    (hs : ∀ a ∈ l, ∀ u ∈ a.us, u.x ∈ Q.sites) (ht : ∀ a ∈ l, Q.t0 ≤ a.t ∧ a.t ≤ Q.t1) :
    ∑ x ∈ Q.sites, ((((v x).n : ℝ) - ν) * φ x Q.t1 - (((w x).n : ℝ) - ν) * φ x Q.t0) =
    (∑ x ∈ Q.sites, ∫ t in Q.t0..Q.t1, ((((wordAt w l t) x).n : ℝ) - ν) * dφ x t) + work φ l := by
  have h0 : Q.t0 ≤ Q.t1 := by have := Q.hlen; unfold Box.t1; linarith
  rw [← sum_site_work Q.sites φ l hs, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h1 := (step_integral h0 (hφ x hx).1 (hφ x hx).2 (((w x).n : ℝ) - ν) (fun a => (siteDn x a : ℝ)) l ht).2
  have h2 : (fun t => ((((wordAt w l t) x).n : ℝ) - ν) * dφ x t) =
      fun t => ((((w x).n : ℝ) - ν) + (l.map fun a => if a.t ≤ t then (siteDn x a : ℝ) else 0).sum) * dφ x t := by
    funext t
    rw [wordAt_site hl h x t]
    have : (((l.map fun a => if a.t ≤ t then siteDn x a else 0).sum : ℤ) : ℝ) =
        (l.map fun a => if a.t ≤ t then (siteDn x a : ℝ) else 0).sum := by
      rw [Int.cast_list_sum, List.map_map]
      congr 1; refine List.map_congr_left fun a _ => ?_
      simp only [Function.comp]; split <;> simp
    push_cast [← this]; ring
  have h3 : ((v x).n : ℝ) = (w x).n + (l.map fun a => (siteDn x a : ℝ)).sum := by
    rw [run_site x l w v h]; push_cast
    congr 1
    rw [List.map_map]; rfl
  rw [h2, h1, h3]
  have h4 : (l.map fun a => (siteDn x a : ℝ) * (φ x Q.t1 - φ x a.t)).sum =
      (l.map fun a => (siteDn x a : ℝ)).sum * φ x Q.t1 - (l.map fun a => (siteDn x a : ℝ) * φ x a.t).sum := by
    clear h h1 h2 h3 hl hs ht
    induction l with
    | nil => simp
    | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [ih]; ring
  rw [h4]; ring

/-! ## The two kernels -/

/-- tail and head of an ordinary move: the site that loses, the site that gains the unit of count -/
def moveEnds (x : Site) (h : Bool) (a a' : Letter) : Site × Site := if a'.n < a.n then (x, nbr x h) else (nbr x h, x)
/-- contribution of a free event: `φ(head) - φ(tail)` for a move, `ς φ(z)` for a pin -/
def evWork (φ : Site → ℝ → ℝ) (t : ℝ) : FreeEvent → ℝ
  | .move x h a _ a' _ => φ (moveEnds x h a a').2 t - φ (moveEnds x h a a').1 t
  | .pin x a a' => ((a'.n - a.n : ℤ) : ℝ) * φ x t

theorem free_work {R : Finset Site} (φ : Site → ℝ → ℝ) (t : ℝ) (ev : FreeEvent) (h : ev.ok R) :
    (ev.units.map fun u => (u.dn : ℝ) * φ u.x t).sum = evWork φ t ev := by
  cases ev with
  | pin x a a' => simp [FreeEvent.units, evWork, Unit1.dn]
  | move x hor a b a' b' =>
    have h4 : (a'.n = a.n - 1 ∧ b'.n = b.n + 1) ∨ (a'.n = a.n + 1 ∧ b'.n = b.n - 1) := by
      have h3 := h.2.2
      revert h3; cases a <;> cases b <;> cases a' <;> cases b' <;> decide
    simp only [FreeEvent.units, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Unit1.dn, evWork, moveEnds]
    rcases h4 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [if_pos (by omega), h1, h2]; push_cast; ring
    · rw [if_neg (by omega), h1, h2]; push_cast; ring

/-- the part of `X_Q(φ)` read from the path: moves and centred occupation -/
def Xpath (Q : Box) (ν : ℝ) (φ dφ : Site → ℝ → ℝ) (w : Word) (l : List Timed) {n : ℕ} (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) : ℝ :=
  (∑ i, if (ev i).isPin then 0 else evWork φ (ts i) (ev i)) +
    ∑ x ∈ Q.sites, ∫ t in Q.t0..Q.t1, ((((wordAt w l t) x).n : ℝ) - ν) * dφ x t
/-- `∑ ς φ` over the free pins -/
def pinWork (φ : Site → ℝ → ℝ) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : ℝ :=
  ∑ i, if (ev i).isPin then evWork φ (ts i) (ev i) else 0
/-- boundary term `∑_x [(n_x-ν)φ]` of a wall -/
def bdry (Q : Box) (ν : ℝ) (φ : Site → ℝ → ℝ) (w w' : Word) : ℝ :=
  ∑ x ∈ Q.sites, ((((w' x).n : ℝ) - ν) * φ x Q.t1 - (((w x).n : ℝ) - ν) * φ x Q.t0)

/-- (B12) for any list of prescribed actions: the general form behind both cases -/
theorem work_identity {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {Q : Box} {w w' : Word} {pres : List Timed}
    {φ dφ : Site → ℝ → ℝ} (hφ : ACOn Q φ dφ) (hs : ∀ a ∈ pres, ∀ u ∈ a.us, u.x ∈ Q.sites)
    (ht : ∀ a ∈ pres, Q.t0 ≤ a.t ∧ a.t ≤ Q.t1) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hts : ts ∈ simplex Q n)
    (h : weight P g b Φ Q w w' pres ts ev ≠ 0) :
    Xpath Q P.ν φ dφ w (allActs pres ts ev) ts ev + pinWork φ ts ev = bdry Q P.ν φ w w' - work φ pres := by
  obtain ⟨hok, ⟨v, hv, hvw⟩, _⟩ := weight_ne h
  have hp := allActs_perm (pres := pres) ts ev
  have h1 := path_parts (l := allActs pres ts ev) hφ P.ν (chron_sorted _) hv (by
    intro a ha u hu
    rcases List.mem_append.1 (hp.mem_iff.1 ha) with h2 | h2
    · exact hs a h2 u hu
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
      exact (free_units _ (hok i)).2.2.1 u hu) (by
    intro a ha
    rcases List.mem_append.1 (hp.mem_iff.1 ha) with h2 | h2
    · exact ht a h2
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h2
      exact ⟨(hts.2 i).1.le, (hts.2 i).2.le⟩)
  have h2 : work φ (allActs pres ts ev) = work φ pres + ∑ i, evWork φ (ts i) (ev i) := by
    rw [work_perm φ hp, work_append]
    congr 1
    simp only [work, List.map_ofFn, List.sum_ofFn, Function.comp_def]
    exact Finset.sum_congr rfl fun i _ => free_work φ _ _ (hok i)
  have h3 : bdry Q P.ν φ w w' = ∑ x ∈ Q.sites, ((((v x).n : ℝ) - P.ν) * φ x Q.t1 - (((w x).n : ℝ) - P.ν) * φ x Q.t0) :=
    Finset.sum_congr rfl fun x hx => by rw [hvw x hx]
  have h4 : ∑ i, evWork φ (ts i) (ev i) =
      (∑ i, if (ev i).isPin then 0 else evWork φ (ts i) (ev i)) + pinWork φ ts ev := by
    unfold pinWork; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp
  rw [h3, h1, h2, h4]
  unfold Xpath
  ring

/-- `φ` at a node -/
def atNode (φ : Site → ℝ → ℝ) (v : Node) : ℝ := φ v.site v.time
/-- `X_Q(φ)` for `Z_G`: path part plus the full edges -/
def XG (Q : Box) (ν : ℝ) (φ dφ : Site → ℝ → ℝ) (lam : Record) (G : Graph) {n : ℕ} (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) : ℝ :=
  Xpath Q ν φ dφ lam.wlo (allActs (presG Q lam G) ts ev) ts ev +
    ∑ e ∈ G.full Q, (G.ne e : ℝ) * (atNode φ (G.node (G.hd e)) - atNode φ (G.node (G.tl e)))

theorem work_presG {R : Node → Prop} {G : Graph} (hG : GraphOk R G) {Q : Box} (hR : ∀ v : Node, v.In Q → R v) (lam : Record)
    (φ : Site → ℝ → ℝ) :
    work φ (presG Q lam G) = ((lam.acts.filter fun a => a.kind = .half).map fun a => (a.u.dn : ℝ) * φ a.u.x a.t).sum +
      ∑ v ∈ G.nodesIn Q, ((G.node v).src : ℝ) * atNode φ (G.node v) +
      ∑ e ∈ G.full Q, (G.ne e : ℝ) * (atNode φ (G.node (G.hd e)) - atNode φ (G.node (G.tl e))) +
      ∑ e ∈ G.crossing Q, (G.sne Q e : ℝ) * atNode φ (G.inner Q e) := by
  unfold presG
  rw [work_append, add_assoc, add_assoc]
  congr 1
  · simp [work, Function.comp_def]
  have h1 : work φ ((G.nodesIn Q).toList.filterMap fun v => (G.node v).timed?) =
      ∑ v ∈ G.nodesIn Q, ((G.node v).dn : ℝ) * atNode φ (G.node v) := by
    unfold work
    refine sum_filterMap_toList _ _ _ (fun v => (v.dn : ℝ) * atNode φ v) ?_ ?_
    · intro v t h; cases v with
      | station => simp [Node.timed?] at h
      | phys x u a a' s o =>
        simp only [Node.timed?, Option.some.injEq] at h; subst h
        simp [Unit1.dn, Node.dn, atNode, Node.site, Node.time]
    · intro v h; cases v with
      | station => simp [Node.dn]
      | phys => simp [Node.timed?] at h
  have h2 := sum_nodes hG Q (fun e v => (G.ne e : ℝ) * atNode φ (G.node v)) (fun e v => -((G.ne e : ℝ) * atNode φ (G.node v)))
  have h3 : ∑ v ∈ G.nodesIn Q, (G.inflow v : ℝ) * atNode φ (G.node v) =
      ∑ e ∈ G.full Q, (G.ne e : ℝ) * (atNode φ (G.node (G.hd e)) - atNode φ (G.node (G.tl e))) +
      ∑ e ∈ G.crossing Q, (G.sne Q e : ℝ) * atNode φ (G.inner Q e) := by
    have e1 : ∑ e ∈ G.full Q, (G.ne e : ℝ) * (atNode φ (G.node (G.hd e)) - atNode φ (G.node (G.tl e))) =
        ∑ e ∈ G.full Q, ((G.ne e : ℝ) * atNode φ (G.node (G.hd e)) + -((G.ne e : ℝ) * atNode φ (G.node (G.tl e)))) :=
      Finset.sum_congr rfl fun e _ => by ring
    have e2 : ∑ e ∈ G.crossing Q, (G.sne Q e : ℝ) * atNode φ (G.inner Q e) = ∑ e ∈ G.crossing Q,
        (if G.innerB Q e then (G.ne e : ℝ) * atNode φ (G.node (G.hd e)) else -((G.ne e : ℝ) * atNode φ (G.node (G.tl e)))) :=
      Finset.sum_congr rfl fun e _ => by
        unfold Graph.sne Graph.inner Graph.end_; cases G.innerB Q e <;> simp
    rw [e1, e2, ← h2]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Graph.inflow
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases a : G.hd e = v <;> by_cases c : G.tl e = v <;> simp [a, c]
  rw [h1, ← h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h4 := (hG.rule v (nodesIn_spec hv).1 (hR _ (nodesIn_spec hv).2)).1
  have h5 : ((G.node v).dn : ℝ) = (G.node v).src + G.inflow v := by rw [h4]; push_cast; ring
  rw [h5]; ring

/-- **(B12) for the marked kernel `Z_G`.** Left: `X_Q(φ)` plus `ς φ` over the free pins and the sources. Right: boundary
term, minus the half-actions, minus `± n_e φ(z_e)` at the ACTUAL inner ends of the crossing edges. -/
theorem B12_marked {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {R : Node → Prop} {G : Graph} (hG : GraphOk R G)
    {Q : Box} (hR : ∀ v : Node, v.In Q → R v) {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1)
    {φ dφ : Site → ℝ → ℝ} (hφ : ACOn Q φ dφ) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hts : ts ∈ simplex Q n)
    (h : weight P g b Φ Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0) :
    XG Q P.ν φ dφ lam G ts ev + (pinWork φ ts ev + ∑ v ∈ G.nodesIn Q, ((G.node v).src : ℝ) * atNode φ (G.node v)) =
      bdry Q P.ν φ lam.wlo lam.whi -
      ((lam.acts.filter fun a => a.kind = .half).map fun a => (a.u.dn : ℝ) * φ a.u.x a.t).sum -
      ∑ e ∈ G.crossing Q, (G.sne Q e : ℝ) * atNode φ (G.inner Q e) := by
  have h1 := work_identity hφ (presG_sites fun a ha => (hs a ha).1) (by
    intro a ha
    unfold presG at ha
    rcases List.mem_append.1 ha with h | h
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
      have := (hs b (List.mem_filter.1 hb).1).2; exact ⟨this.1.le, this.2.le⟩
    · obtain ⟨v, hv, h1⟩ := List.mem_filterMap.1 h
      have h2 := (nodesIn_spec (Finset.mem_toList.1 hv)).2.2
      cases h3 : G.node v with
      | station => rw [h3] at h1; simp [Node.timed?] at h1
      | phys x t c c' s o =>
        rw [h3] at h1 h2; simp only [Node.timed?, Option.some.injEq] at h1; subst h1
        exact ⟨h2.1.le, h2.2.le⟩) hts h
  rw [work_presG hG hR lam φ] at h1
  unfold XG
  linarith

theorem split_kinds {A : Type*} [AddCommGroup A] (F : Action → A) (l : List Action) :
    (l.filter fun a => a.kind = .added) = [] →
      (l.map F).sum = ((l.filter fun a => a.kind = .half).map F).sum + ((l.filter fun a => a.kind = .cap).map F).sum := by
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    cases hk : a.kind <;> simp only [List.filter_cons, hk, decide_true, if_true, reduceCtorEq, decide_false,
      Bool.false_eq_true, if_false, List.map_cons, List.sum_cons] at h ⊢
    · rw [ih h]; abel
    · rw [ih h]; abel

/-- **(B12) for `Z_∘`**: the last sum is over the caps, at their positions. -/
theorem B12_circ {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {Q : Box} {lam : Record} (h0 : lam.added = [])
    (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1)
    {φ dφ : Site → ℝ → ℝ} (hφ : ACOn Q φ dφ) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} (hts : ts ∈ simplex Q n)
    (h : weight P g b Φ Q lam.wlo lam.whi lam.timed ts ev ≠ 0) :
    Xpath Q P.ν φ dφ lam.wlo (allActs lam.timed ts ev) ts ev + pinWork φ ts ev = bdry Q P.ν φ lam.wlo lam.whi -
      ((lam.acts.filter fun a => a.kind = .half).map fun a => (a.u.dn : ℝ) * φ a.u.x a.t).sum -
      (lam.caps.map fun a => (a.u.dn : ℝ) * φ a.u.x a.t).sum := by
  have h1 := work_identity hφ (timed_sites fun a ha => (hs a ha).1) (by
    intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
    exact ⟨(hs c hc).2.1.le, (hs c hc).2.2.le⟩) hts h
  rw [h1, sub_sub]
  congr 1
  unfold work Record.timed Record.caps
  rw [List.map_map]
  have := split_kinds (fun a => (a.u.dn : ℝ) * φ a.u.x a.t) lam.acts h0
  rw [← this]
  congr 1
  exact List.map_congr_left fun a _ => by simp

/-- Last sentence of B.5(2): without pins (free or prescribed) `X_Q(φ)` is the same for all histories with the same `λ` and
graph. (True for every `φ`, not only affine ones; affine `φ` makes `X_Q(φ)` the tilt.) -/
theorem work_fixed {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Φ : History → ℝ} {R : Node → Prop} {G : Graph} (hG : GraphOk R G)
    {Q : Box} (hR : ∀ v : Node, v.In Q → R v) {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1)
    {φ dφ : Site → ℝ → ℝ} (hφ : ACOn Q φ dφ) (hsrc : ∀ v ∈ G.nodesIn Q, (G.node v).src = 0)
    {n n' : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {ts' : Fin n' → ℝ} {ev' : Fin n' → FreeEvent}
    (hts : ts ∈ simplex Q n) (hts' : ts' ∈ simplex Q n')
    (h : weight P g b Φ Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0)
    (h' : weight P g b Φ Q lam.wlo lam.whi (presG Q lam G) ts' ev' ≠ 0)
    (np : ∀ i, (ev i).isPin = false) (np' : ∀ i, (ev' i).isPin = false) :
    XG Q P.ν φ dφ lam G ts ev = XG Q P.ν φ dφ lam G ts' ev' := by
  have a := B12_marked hG hR hs hφ hts h
  have b := B12_marked hG hR hs hφ hts' h'
  have e1 : pinWork φ ts ev = 0 := Finset.sum_eq_zero fun i _ => by simp [np i]
  have e2 : pinWork φ ts' ev' = 0 := Finset.sum_eq_zero fun i _ => by simp [np' i]
  have e3 : ∑ v ∈ G.nodesIn Q, ((G.node v).src : ℝ) * atNode φ (G.node v) = 0 :=
    Finset.sum_eq_zero fun v hv => by rw [hsrc v hv]; simp
  rw [e1, e3] at a; rw [e2, e3] at b
  linarith

#print axioms B12_marked
#print axioms B12_circ
#print axioms work_fixed
end FH.B
