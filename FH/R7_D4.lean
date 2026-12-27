/-
FH.R7_D4: **Theorem D.4 (l. 3139-3151)**, kernel form: for every admitted record (with the cap order `CapOrd` of test 3) the kernel is at least `exp(-300 s^{3+7σ})`, times `g^{|m|}` on regular sides. Any potential that is
bounded below by `-3 vol`, any field `|b_i| ≤ 1`, any `H` (`∞` included). No axioms, no `sorry`.
-/
import FH.R7_Prog
import FH.F_Cite
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH FH.Fin
variable {R : Finset Site} {D : ℕ}

/-! ## Events before and after -/
theorem snocT {B W : Word} {N : List FreeEvent} (hN : go N B = some W) {c : ℕ} (hc : N.length ≤ c) {K F : ℕ} : ∀ (r : List (Timed × List FreeEvent)) (L : List FreeEvent) (w : Word), (go L w).bind (goA r) = some B → Szt K F L r →
    ∃ L' r', r'.map Prod.fst = r.map Prod.fst ∧ (go L' w).bind (goA r') = some W ∧ (∀ e ∈ evs L' r', e ∈ evs L r ∨ e ∈ N) ∧ pins (evs L' r') = pins (evs L r) + pins N ∧ Szt K (F + c) L' r' ∧ (r ≠ [] → L' = L)
  | [], L, w, h, s => by
    refine ⟨L ++ N, [], rfl, ?_, fun e he => by simpa [evs] using he, by simp [evs, pins_append], by simp only [Szt, List.length_append] at *; omega, fun h => absurd rfl h⟩
    have : go L w = some B := by revert h; cases go L w <;> simp [goA]
    rw [go_append, this]; simp [goA, hN]
  | (b, L1) :: r, L, w, h, s => by
    obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 h
    simp only [goA, Option.bind_assoc] at h2
    obtain ⟨u, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
    obtain ⟨L', r', a1, a2, a3, a4, a5, -⟩ := snocT hN hc r L1 u h4 s.2
    refine ⟨L, (b, L') :: r', by simp [a1], ?_, fun e he => ?_, by rw [evs_cons, evs_cons, pins_append, pins_append, a4, add_assoc], ⟨s.1, a5⟩, fun _ => rfl⟩
    · rw [h1]; simp only [Option.bind_some, goA, Option.bind_assoc, h3]; exact a2
    · rw [evs_cons] at he ⊢
      rcases List.mem_append.1 he with he | he
      · exact Or.inl (List.mem_append_left _ he)
      · exact (a3 e he).imp (List.mem_append_right _) id
theorem Szt.mono {K F K' F' : ℕ} (h1 : K ≤ K') (h2 : F ≤ F') : ∀ {r : List (Timed × List FreeEvent)} {L : List FreeEvent}, Szt K F L r → Szt K' F' L r
  | [], _, h => le_trans h h2
  | _ :: _, _, h => ⟨h.1.trans h1, Szt.mono h1 h2 h.2⟩
theorem frame {w A B W : Word} {a pa b pb p f K F np : ℕ} {as : List (ℝ × Unit1)} (h1 : Reach R a pa w A) (h2 : Reach R b pb B W)
    (h : ∃ L r, r.map Prod.fst = as.map tm ∧ (go L A).bind (goA r) = some B ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ np ∧ Sz p f K F L r) :
    ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some W ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ pa + np + pb ∧ Sz (a + p) (a + (f + b)) K (F + b) L r := by
  obtain ⟨M, m1, m2, m3, m4⟩ := h1
  obtain ⟨N, n1, n2, n3, n4⟩ := h2
  obtain ⟨L, r, e1, e2, e3, e4, e5⟩ := h
  have : ∃ L' r', r'.map Prod.fst = r.map Prod.fst ∧ (go L' A).bind (goA r') = some W ∧ (∀ e ∈ evs L' r', e ∈ evs L r ∨ e ∈ N) ∧ pins (evs L' r') = pins (evs L r) + pins N ∧ Sz p (f + b) K (F + b) L' r' := by
    match r, e5 with
    | [], e5 =>
      obtain ⟨L', r', a1, a2, a3, a4, a5, -⟩ := snocT n4 n2 (K := 0) (F := f) [] L A e2 e5
      match r', a1 with
      | [], _ => exact ⟨L', [], rfl, a2, a3, a4, a5⟩
    | q :: r, e5 =>
      obtain ⟨v, h1, h2⟩ := Option.bind_eq_some_iff.1 e2
      obtain ⟨t, L1⟩ := q
      simp only [goA, Option.bind_assoc] at h2
      obtain ⟨u, h3, h4⟩ := Option.bind_eq_some_iff.1 h2
      obtain ⟨L2, r2, b1, b2, b3, b4, b5, -⟩ := snocT n4 n2 r L1 u h4 e5.2
      refine ⟨L, (t, L2) :: r2, by simp [b1], ?_, fun e he => ?_, by rw [evs_cons, evs_cons, pins_append, pins_append, b4, add_assoc], ⟨e5.1, b5⟩⟩
      · rw [h1]; simp only [Option.bind_some, goA, Option.bind_assoc, h3]; exact b2
      · rw [evs_cons] at he ⊢
        rcases List.mem_append.1 he with he | he
        · exact Or.inl (List.mem_append_left _ he)
        · exact (b3 e he).imp (List.mem_append_right _) id
  obtain ⟨L', r', a1, a2, a3, a4, a5⟩ := this
  refine ⟨M ++ L', r', a1.trans e1, by rw [go_append, m4]; exact a2, fun e he => ?_, ?_, a5.add m2⟩
  · rw [evs_app] at he
    rcases List.mem_append.1 he with he | he
    · exact m1 e he
    · exact (a3 e he).elim (e3 e) (n1 e)
  · rw [evs_app, pins_append, a4]; omega

/-! ## The bound of one program -/
theorem lst_mem : ∀ (l : List ℝ) (a : ℝ), lst a l = a ∨ lst a l ∈ l
  | [], _ => Or.inl rfl
  | t :: l, a => by
    simp only [lst]
    rcases lst_mem l t with h | h
    · exact Or.inr (by rw [h]; exact List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h)
theorem inc_of {T : ℝ} : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ), a < T → (∀ x ∈ r.map fun q => q.1.t, a < x ∧ x < T) → (r.map fun q => q.1.t).Pairwise (· < ·) → Inc T a r
  | [], _, h, _, _ => h
  | (b, L) :: r, a, h, h1, h2 => by
    rw [List.map_cons, List.pairwise_cons] at h2
    have h3 := h1 b.t (by simp)
    exact ⟨h3.1, inc_of r b.t h3.2 (fun x hx => ⟨h2.1 x hx, (h1 x (List.mem_cons_of_mem _ hx)).2⟩) h2.2⟩
theorem lam1_le {q x : ℝ} (h0 : 0 < q) (h1 : q ≤ 1) (h : q ≤ x) : lam1 x ≤ Real.log (1 / q) :=
  max_le (Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)) (Real.log_le_log (by have := h0.trans_le h; positivity) (one_div_le_one_div_of_le h0 h))
theorem low (P : Params) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {b : Fin 3 → ℝ} {β E : ℝ} (hb : ∀ i, |b i| ≤ β) {Φ : History → ℝ} (hΦ : ∀ h, -E ≤ Φ h) (Q : Box) {w W w' : Word} {pres : List Timed} {as : List (ℝ × Unit1)} {R : Finset Site}
    (hR : R = Q.sites) {np K F : ℕ} (hKF : K ≤ F) (hp : pres.Perm (as.map tm)) (e : ∃ L r, r.map Prod.fst = as.map tm ∧ (go L w).bind (goA r) = some W ∧ (∀ e ∈ evs L r, e.ok R) ∧ pins (evs L r) ≤ np ∧ Sz F F K F L r)
    (so : as.Pairwise fun a b => a.1 < b.1) {q U : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (ht : ∀ a ∈ as, q ≤ a.1 - Q.t0 ∧ q ≤ Q.t1 - a.1) (hl : 1 ≤ Q.len)
    (hU : Real.log (max 1 (2 / P.τ)) + Real.log (F + 1) ≤ U) (hv : ∀ x ∈ Q.sites, W x = w' x) :
    ENNReal.ofReal (g ^ np * Real.exp (-(2 * (F * (U + Real.log (1 / q))) + K * gsm (fun g => U + lam1 g) (as.map (·.1))) - Xp P Q β E (K * as.length + 2 * F))) ≤ kernel P g b Φ Q w w' pres := by
  subst hR
  obtain ⟨L, r, e1, e2, e3, e4, e5⟩ := e
  have β0 : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  have F0 : (0 : ℝ) ≤ F := Nat.cast_nonneg _
  have U0 : 0 ≤ U := le_trans (add_nonneg (Real.log_nonneg (le_max_left _ _)) (Real.log_nonneg (by linarith))) hU
  have tms : r.map (fun q => q.1.t) = as.map (·.1) := by
    have := congrArg (List.map Timed.t) e1
    simpa [List.map_map, Function.comp_def, tm] using this
  have len : r.length = as.length := by simpa using congrArg List.length e1
  have hin : ∀ x ∈ r.map fun q => q.1.t, q ≤ x - Q.t0 ∧ q ≤ Q.t1 - x := by
    rw [tms]; intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact ht a ha
  have e6 : Szt F F L r := by
    match r, e5 with
    | [], e5 => exact e5
    | _ :: r, e5 => exact ⟨e5.1, Szt.mono hKF le_rfl e5.2⟩
  have hlen : ((evs L r).length : ℝ) ≤ K * as.length + 2 * F := by
    have : (evs L r).length ≤ K * r.length + 2 * F := by
      match r, e5 with
      | [], e5 => have := Szt.len (r := []) (K := K) (F := F) e5; simp at this ⊢; omega
      | (b', L1) :: r, e5 =>
        have := Szt.len e5.2; have := e5.1
        rw [evs_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
    rw [len] at this; exact_mod_cast this
  have t01 : Q.t1 - Q.t0 = Q.len := by unfold Box.t1; ring
  have k := ker_pg P h0 h1 hb hΦ Q (w := w) (w' := w') (pres := pres) L r (by rw [e1]; exact hp) (inc_of r _ (by have := Q.hlen; linarith) (fun x hx => by have := hin x hx; constructor <;> linarith) (by
      rw [tms, List.pairwise_map]; exact so)) e3 (U := U) (fun M hM => by
      have := Szt.all le_rfl le_rfl e6 M hM
      have h2 : ((M.length : ℕ) : ℝ) ≤ F := by exact_mod_cast this
      exact le_trans (by gcongr) hU) e2 hv
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) k
  have g0 : g ^ np ≤ g ^ pins (evs L r) := pow_le_pow_of_le_one h0 h1 e4
  refine mul_le_mul g0 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
  have c := cst_le (T := Q.t1) U0 (p := F) (f := F) (K := K) (F := F) le_rfl le_rfl Q.t0 L r e5
  have x1 : U + lam1 (fst' Q.t1 (r.map fun q => q.1.t) - Q.t0) ≤ U + Real.log (1 / q) := by
    refine add_le_add le_rfl (lam1_le hq0 hq1 ?_)
    match r, hin with
    | [], _ => simp only [List.map_nil, fst']; linarith
    | q' :: r, hin => exact (hin q'.1.t (by simp)).1
  have x2 : U + lam1 (Q.t1 - lst Q.t0 (r.map fun q => q.1.t)) ≤ U + Real.log (1 / q) := by
    refine add_le_add le_rfl (lam1_le hq0 hq1 ?_)
    rcases lst_mem (r.map fun q => q.1.t) Q.t0 with h | h
    · rw [h]; linarith
    · exact (hin _ h).2
  rw [tms] at c x1 x2
  have y1 := mul_le_mul_of_nonneg_left x1 F0
  have y2 := mul_le_mul_of_nonneg_left x2 F0
  have y3 : Xp P Q β E (evs L r).length ≤ Xp P Q β E (K * as.length + 2 * F) := by
    unfold Xp; push_cast
    have := mul_le_mul_of_nonneg_left hlen β0
    nlinarith
  push_cast at y3 ⊢
  linarith

/-! ## The prescribed actions in chronological order -/
def tu (a : Action) : ℝ × Unit1 := (a.t, a.u)
def srt (l : List Action) : List Action := l.mergeSort fun a b => decide (a.t ≤ b.t)
theorem srt_perm (l : List Action) : (srt l).Perm l := List.mergeSort_perm _ _
theorem srt_t (l : List Action) : (srt l).map (·.t) = (l.map (·.t)).mergeSort fun a b => decide (a ≤ b) := by
  refine List.eq_of_perm_of_sorted (r := fun a b : ℝ => a ≤ b) (((srt_perm l).map _).trans (List.mergeSort_perm _ _).symm) ?_ ?_
  · refine List.pairwise_map.2 ?_
    refine (List.sorted_mergeSort (le := fun a b : Action => decide (a.t ≤ b.t)) (fun a b c h1 h2 => ?_) (fun a b => ?_) l).imp fun h => by simpa using h
    · simp only [decide_eq_true_eq] at *; exact h1.trans h2
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  · refine (List.sorted_mergeSort (le := fun a b : ℝ => decide (a ≤ b)) (fun a b c h1 h2 => ?_) (fun a b => ?_) _).imp fun h => by simpa using h
    · simp only [decide_eq_true_eq] at *; exact h1.trans h2
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
theorem srt_lt {l : List Action} (h : (l.map (·.t)).Nodup) : (srt l).Pairwise fun a b => a.t < b.t := by
  have h1 : (srt l).Pairwise fun a b => a.t ≤ b.t := by
    refine (List.sorted_mergeSort (le := fun a b : Action => decide (a.t ≤ b.t)) (fun a b c h1 h2 => ?_) (fun a b => ?_) l).imp fun h => by simpa using h
    · simp only [decide_eq_true_eq] at *; exact h1.trans h2
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _
  have h2 : (srt l).Pairwise fun a b => a.t ≠ b.t := by
    have := (((srt_perm l).map (·.t)).nodup_iff).2 h
    rwa [List.Nodup, List.pairwise_map] at this
  exact (h1.and h2).imp fun h => lt_of_le_of_ne h.1 h.2
/-- the first `i` are those before the `i`-th time -/
theorem take_eq : ∀ (l : List Action), (l.Pairwise fun a b => a.t < b.t) → ∀ (i : ℕ) (h : i < l.length), l.take i = l.filter fun a => decide (a.t < l[i].t)
  | [], _, i, h => by simp at h
  | a :: l, p, 0, h => by
    rw [List.pairwise_cons] at p
    symm; rw [List.take_zero, List.filter_eq_nil_iff]
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · simp
    · simpa using (p.1 b hb).le
  | a :: l, p, i + 1, h => by
    rw [List.pairwise_cons] at p
    have h' : i < l.length := by simpa using h
    rw [List.take_succ_cons, List.getElem_cons_succ, List.filter_cons_of_pos (by simpa using p.1 _ (List.getElem_mem h')), take_eq l p.2 i h']
theorem sumDn_perm {l l' : List Action} (h : l.Perm l') : sumDn l = sumDn l' := (h.map _).sum_eq
theorem sn_tu (l : List Action) : sn (l.map tu) = sumDn l := by unfold sn sumDn; rw [List.map_map]; rfl
theorem sn_take {l : List Action} (h : (l.map (·.t)).Nodup) {i : ℕ} (hi : i < ((srt l).map tu).length) : ∃ θ, sn (((srt l).map tu).take i) = sumDn (l.filter fun a => decide (a.t < θ)) := by
  rw [List.length_map] at hi
  exact ⟨_, by rw [← List.map_take, sn_tu, take_eq _ (srt_lt h) i hi]; exact sumDn_perm ((srt_perm l).filter _)⟩
theorem gsm_gaps (f : ℝ → ℝ) (l : List ℝ) : ((gaps l).map f).sum = gsm f (l.mergeSort fun a b => decide (a ≤ b)) := by
  unfold gaps; dsimp only
  generalize (l.mergeSort fun a b => decide (a ≤ b)) = m
  cases m with
  | nil => rfl
  | cons t m =>
    simp only [List.tail_cons, gsm]
    induction m generalizing t with
    | nil => rfl
    | cons u m ih => simp only [List.zip_cons_cons, List.map_cons, List.sum_cons, gsum]; rw [ih u]
theorem gsm_le {f f' : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ x, 0 < x → f x ≤ f' x + c) : ∀ {l : List ℝ}, l.Pairwise (· < ·) → gsm f l ≤ gsm f' l + l.length * c := by
  have : ∀ (l : List ℝ) (t : ℝ), (t :: l).Pairwise (· < ·) → gsum f t l ≤ gsum f' t l + l.length * c := by
    intro l; induction l with
    | nil => intro t _; simp [gsum]
    | cons u l ih =>
      intro t p
      rw [List.pairwise_cons] at p
      have := h (u - t) (sub_pos.2 (p.1 u List.mem_cons_self)); have := ih u p.2
      simp only [gsum, List.length_cons]; push_cast; linarith
  intro l p
  cases l with
  | nil => simp [gsm]
  | cons t l => have := this l t p; simp only [gsm, List.length_cons]; push_cast; linarith
theorem face_sum (l : List Action) : sumDn l = ∑ f : Face, sumDn (l.filter fun a => decide (a.f = f)) := by
  induction l with
  | nil => simp [sumDn]
  | cons a l ih =>
    have : ∀ f : Face, sumDn ((a :: l).filter fun a => decide (a.f = f)) = (if a.f = f then a.u.dn else 0) + sumDn (l.filter fun a => decide (a.f = f)) := fun f => by
      by_cases h : a.f = f <;> simp [h, sumDn]
    simp only [this, Finset.sum_add_distrib, ← ih]; simp [sumDn]

/-! ## The count along an admitted record -/
section adm
variable {P : Params} {Q : Box} {lam : Record}
theorem top_all (B : ℕ) (f : Face) : (⟨f, 0, 0, 0⟩ : Tile) ∈ allTiles B Q := by
  refine Finset.mem_biUnion.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), ?_⟩
  simp [tilesAt]
theorem noAdd (ha : lam.added = []) {a : Action} (h : a ∈ lam.acts) : a.kind ≠ .added := fun hk => by
  have : a ∈ lam.added := List.mem_filter.2 ⟨h, by simp [hk]⟩
  rw [ha] at this; simp at this
theorem clock_eq (ha : lam.added = []) : lam.clock = lam.acts.map (·.t) := by
  unfold Record.clock; rw [List.filter_eq_self.2 fun a h => by simpa using noAdd ha h]
/-- caps are the only actions on the time faces -/
theorem caps_top (hw : WellFormed Q lam) (ha : lam.added = []) {f : Face} (hf : f.temporal = true) : capsOn Q lam ⟨f, 0, 0, 0⟩ = lam.acts.filter fun a => decide (a.f = f) := by
  unfold capsOn; rw [onTile_top hw ha, List.filter_eq_self]
  intro a h
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h
  have e : a.f = f := by simpa using h2
  have k := noAdd ha h1
  cases hk : a.kind with
  | half => have := ((hw a h1).2.2.2.1 hk).1; rw [e, hf] at this; cases this
  | cap => simp
  | added => exact absurd hk k
/-- regular side: the letter count at every time (l. 3148; here Lemma B.4 is used) -/
theorem count_ok (hw : WellFormed Q lam) (ha : lam.added = []) (ho : CapOrd P.B Q lam) {h : ℝ} (hb : ∀ f : Face, ¬ Bad P h Q lam ⟨f, 0, 0, 0⟩) :
    |(count Q.sites lam.wlo : ℝ) - P.ν * Q.sites.card| ≤ h * Q.s ^ 2 ∧ |(count Q.sites lam.whi : ℝ) - P.ν * Q.sites.card| ≤ h * Q.s ^ 2 ∧
    Mobile Q.sites lam.wlo ∧ Mobile Q.sites lam.whi ∧ ∀ θ, |(sumDn (lam.acts.filter fun a => decide (a.t < θ)) : ℝ)| ≤ 8 * (h * Q.s ^ 2) + 2 := by
  have wd : ∀ f : Face, (⟨f, 0, 0, 0⟩ : Tile).width Q = Q.s := fun f => by simp [Tile.width]
  have b1 := hb .tlo; have b2 := hb .thi
  unfold Bad at b1 b2
  simp only [Face.temporal, if_true, wd, sites_top Q .tlo rfl, sites_top Q .thi rfl, NP, reduceCtorEq, if_false, not_or, not_lt, not_not, flux, onTile_top hw ha] at b1 b2
  refine ⟨b1.1, b2.1, b1.2.2, b2.2.2, fun θ => ?_⟩
  -- one face
  have tmp : ∀ f : Face, f.temporal = true → |(sumDn (lam.acts.filter fun a => decide (a.f = f)) : ℝ)| ≤ 2 * (h * Q.s ^ 2) →
      |(sumDn ((lam.acts.filter fun a => decide (a.t < θ)).filter fun a => decide (a.f = f)) : ℝ)| ≤ 2 * (h * Q.s ^ 2) + 1 := fun f hf k => by
    have := (ho _ (top_all P.B f) hf θ).1
    rw [caps_top hw ha hf, List.filter_filter] at this
    rw [List.filter_filter]
    have e : (lam.acts.filter fun a => decide (a.f = f) && decide (a.t < θ)) = lam.acts.filter fun a => decide (a.t < θ) && decide (a.f = f) := List.filter_congr fun a _ => Bool.and_comm _ _
    rw [e]
    have h2 : ((|sumDn (lam.acts.filter fun a => decide (a.t < θ) && decide (a.f = f))| : ℤ) : ℝ) ≤ ((|sumDn (lam.acts.filter fun a => decide (a.f = f))| + 1 : ℤ) : ℝ) := by exact_mod_cast this
    push_cast at h2; linarith
  have lat : ∀ f : Face, f.temporal = false → |(sumDn ((lam.acts.filter fun a => decide (a.t < θ)).filter fun a => decide (a.f = f)) : ℝ)| ≤ h * Q.s ^ 2 := fun f hf => by
    have := hb f
    unfold Bad at this
    simp only [hf, Bool.false_eq_true, if_false, wd, onTile_top hw ha, not_exists, not_or, not_lt] at this
    have := (this θ).1
    rw [List.filter_filter] at this ⊢
    rwa [show (lam.acts.filter fun a => decide (a.f = f) && decide (a.t < θ)) = lam.acts.filter fun a => decide (a.t < θ) && decide (a.f = f) from List.filter_congr fun a _ => Bool.and_comm _ _]
  have t1 := tmp .tlo rfl (by have h1 := abs_le.1 b1.1; have h2 := abs_le.1 b1.2.1; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have t2 := tmp .thi rfl (by have h1 := abs_le.1 b2.1; have h2 := abs_le.1 b2.2.1; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2])
  have l1 := lat .x1lo rfl; have l2 := lat .x1hi rfl; have l3 := lat .x2lo rfl; have l4 := lat .x2hi rfl
  rw [face_sum (lam.acts.filter _)]
  have u : (Finset.univ : Finset Face) = {.x1lo, .x1hi, .x2lo, .x2hi, .tlo, .thi} := by decide
  rw [u]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, not_false_iff, or_self, Finset.sum_singleton]
  push_cast
  rw [abs_le] at *
  constructor <;> linarith [t1.1, t1.2, t2.1, t2.2, l1.1, l1.2, l2.1, l2.2, l3.1, l3.2, l4.1, l4.2]
end adm
end FH.R7
