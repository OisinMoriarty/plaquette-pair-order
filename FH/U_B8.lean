/-
FH.U_B8: **Lemma B.8, (B16) (l. 735, 747) PROVED for the types of Part F** (`Need_B_8`): graphs `FH.Graph`, exteriors `ExtM`, list markers.
FH.BR_Dom proves it for the types of Part B only. The proof is the same: weight against the Poisson process, Lemma B.5(1) for the graph (`pins_ge`), rewards by packing.
No axioms, no `sorry`.
-/
import FH.U_FMeas
import FH.U_C11
import FH.BR_B16
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.BR
open FH FH.B FH.Fin
/-- `weight_le` for any bounded `Φ`-part -/
theorem weight_leF {P : Params} {Cμ : ℝ} (hS : Stand Cμ P) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Ψ : History → ℝ}
    {Q : Box} (hΨ : ∀ h, |Ψ h| ≤ P.ε₀ * (3 * Q.vol)) (w w' : Word) (pres : List Timed) {n : ℕ}
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P g b Ψ Q w w' pres ts ev ≤ er (g ^ nPin ev) * er (∏ i, okRate P b Q (ev i)) * er (Real.exp (cV P Cμ * Q.vol)) := by
  by_cases hw : weight P g b Ψ Q w w' pres ts ev = 0
  · rw [hw]; exact zero_le _
  have hok := (weight_ne hw).1
  obtain ⟨e0, e1, hμ, n0, n2⟩ := hS
  have t := P.hτ
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  unfold weight
  simp only
  split
  swap
  · exact zero_le _
  set l := allActs pres ts ev
  set occ := occupation Q w l
  have ho := abs_le.1 (occ_bounds Q w l)
  have hφ := (abs_le.1 (hΨ ⟨w, l⟩)).2
  have key : P.τ * P.μ * occ + ∑ i, b i * current P Q ev occ i + Ψ ⟨w, l⟩ ≤ ∑ i, mvE b (ev i) + cV P Cμ * Q.vol := by
    have a1 : P.τ * P.μ * occ ≤ 2 * P.τ * |Cμ| * Q.vol := by
      have h1 : |P.μ * occ| ≤ |Cμ| * (2 * Q.vol) := by
        rw [abs_mul]
        have : |P.μ| ≤ |Cμ| := hμ.trans (by nlinarith [le_abs_self Cμ, abs_nonneg Cμ])
        exact mul_le_mul this (occ_bounds Q w l) (abs_nonneg _) (abs_nonneg _)
      have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h1) t.le
      nlinarith
    have a2 : ∑ i, b i * current P Q ev occ i = ∑ i, mvE b (ev i) + b 2 * (occ - P.ν * Q.vol) := by
      simp only [Fin.sum_univ_three, current, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      cases ev i with
      | pin => simp [mvE]
      | move x h => cases h <;> simp [mvE]
    have a3 : b 2 * (occ - P.ν * Q.vol) ≤ 4 * Q.vol := by
      have h1 : |occ - P.ν * Q.vol| ≤ 4 * Q.vol := by rw [abs_le]; constructor <;> nlinarith
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ 1 * |occ - P.ν * Q.vol| := mul_le_mul_of_nonneg_right ((abs_le_n3 b 2).trans hb) (abs_nonneg _)
        _ ≤ _ := by rw [one_mul]; exact h1
    have a4 : P.ε₀ * (3 * Q.vol) ≤ 3 * Q.vol := by nlinarith
    unfold cV; rw [a2]; nlinarith
  rw [er, er, er, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => okRate_nonneg _ _ _ _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have amp0 : ∀ i, 0 ≤ amplitude P g (ev i) := fun i => by cases ev i <;> simp only [amplitude] <;> positivity
  calc _ ≤ (∏ i, amplitude P g (ev i)) * Real.exp (∑ i, mvE b (ev i) + cV P Cμ * Q.vol) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (Finset.prod_nonneg fun i _ => amp0 i)
    _ = (∏ i, amplitude P g (ev i) * Real.exp (mvE b (ev i))) * Real.exp (cV P Cμ * Q.vol) := by
        rw [Real.exp_add, Real.exp_sum, Finset.prod_mul_distrib]; ring
    _ ≤ (∏ i, g ^ (if (ev i).isPin then 1 else 0) * rate P b (ev i)) * Real.exp (cV P Cμ * Q.vol) := by
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod (fun i _ => mul_nonneg (amp0 i) (Real.exp_pos _).le) fun i _ => amp_rate (hok i)) (Real.exp_pos _).le
    _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        congr 2
        · congr 1; unfold nPin; rw [Finset.card_filter]
        · exact Finset.prod_congr rfl fun i _ => by unfold okRate; rw [if_pos (hok i)]


end FH.BR
namespace FH.U
open FH FH.Fin
/-! ## Lemma B.5(1) for `FH.Graph` -/
open Classical in
/-- signed label of a crossing edge at its inner end -/
def sneF (Q : Box) (G : Graph) (e : Fin G.E) : ℤ := if (G.node (G.edge e).hd).In Q then (G.edge e).ne else -(G.edge e).ne
open Classical in
theorem node_bal {Q : Box} {G : Graph} (hG : FH.GraphOk Q G) :
    ∑ v, (if (G.node v).In Q then (G.node v).dn else 0) = sSrc Q G + ∑ e, if Crossing Q G e then sneF Q G e else 0 := by
  have h1 : ∀ v, (if (G.node v).In Q then (G.node v).dn else 0) = (if (G.node v).In Q then (G.node v).src else 0) +
      ∑ e, (if (G.node v).In Q then ((if (G.edge e).hd = v then (G.edge e).ne else 0) - if (G.edge e).tl = v then (G.edge e).ne else 0) else 0) := by
    intro v
    by_cases hv : (G.node v).In Q
    · have := (hG.rule v hv).1
      simp only [hv, if_true]
      rw [Finset.sum_sub_distrib, this]; ring
    · simp [hv]
  rw [Finset.sum_congr rfl fun v _ => h1 v, Finset.sum_add_distrib, Finset.sum_comm]
  unfold sSrc
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  have h2 : ∀ v, (if (G.node v).In Q then ((if (G.edge e).hd = v then (G.edge e).ne else 0) - if (G.edge e).tl = v then (G.edge e).ne else 0) else 0) =
      (if (G.edge e).hd = v then (if (G.node v).In Q then (G.edge e).ne else 0) else 0) - if (G.edge e).tl = v then (if (G.node v).In Q then (G.edge e).ne else 0) else 0 := by
    intro v; by_cases a : (G.node v).In Q <;> simp [a]
  rw [Finset.sum_congr rfl fun v _ => h2 v, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  unfold Crossing sneF
  by_cases a : (G.node (G.edge e).hd).In Q <;> by_cases b : (G.node (G.edge e).tl).In Q <;> simp [a, b]

theorem sum_nodesF {N : ℕ} (nd : Fin N → Node) (p : Fin N → Bool) :
    listDn (((List.finRange N).filter p).filterMap fun v => (nd v).timed?) = ∑ v, if p v then (nd v).dn else 0 := by
  have : ∀ l : List (Fin N), listDn ((l.filter p).filterMap fun v => (nd v).timed?) = (l.map fun v => if p v then (nd v).dn else 0).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      by_cases h : p a
      · rw [List.filter_cons_of_pos h, List.map_cons, List.sum_cons, if_pos h, ← ih]
        cases hn : nd a with
        | station x j => rw [List.filterMap_cons_none (by simp [hn, Node.timed?])]; simp [Node.dn]
        | phys x u c c' s b =>
          rw [List.filterMap_cons_some (b := ⟨u, [⟨x, c, c'⟩], s != 0⟩) (by simp [hn, Node.timed?])]
          simp [listDn, unitsDn, Unit1.dn, Node.dn]
      · rw [List.filter_cons_of_neg h, List.map_cons, List.sum_cons, if_neg h, zero_add, ih]
  rw [this, ← List.ofFn_eq_map, List.sum_ofFn]

open Classical in
theorem presG_sitesF {G : Graph} {Q : Box} {lam : Record} (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) : ∀ a ∈ presG Q lam G, ∀ u ∈ a.us, u.x ∈ Q.sites := by
  intro a ha u hu
  unfold presG at ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 h
    rw [List.mem_singleton.1 hu]; exact hs b (List.mem_filter.1 hb).1
  · obtain ⟨v, hv, h1⟩ := List.mem_filterMap.1 h
    have h2 := of_decide_eq_true (List.mem_filter.1 hv).2
    cases h3 : G.node v with
    | station => rw [h3] at h1; simp [Node.timed?] at h1
    | phys x t c c' s o =>
      rw [h3] at h1 h2; simp only [Node.timed?, Option.some.injEq] at h1; subst h1
      rw [List.mem_singleton.1 hu]; exact h2.1

open Classical in
/-- **B.5(1)**: in a history of nonzero weight the number of pins, free and prescribed, is at least `|m_Q|` -/
theorem pins_ge {P : Params} {g : ℝ} {b : Fin 3 → ℝ} {Ψ : History → ℝ} {Q : Box} {G : Graph} (hG : FH.GraphOk Q G) {rk : RankRule} {lam : Record}
    (hc : lam.caps.Perm (capsOf rk Q G)) (h0 : lam.added = []) (hs : ∀ a ∈ lam.acts, a.u.x ∈ Q.sites) {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (h : weight P g b Ψ Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0) : (netCount Q lam).natAbs ≤ B.nPin ev + nSrc Q G := by
  have h1 := (history_count (presG_sitesF hs) h).1
  have h2 : listDn (presG Q lam G) = sumDn (lam.acts.filter fun a => a.kind ≠ .cap) + (sSrc Q G + ∑ e, if Crossing Q G e then sneF Q G e else 0) := by
    unfold presG
    rw [listDn_append, sum_nodesF, ← node_bal hG]
    congr 1
    · simp [listDn, sumDn, unitsDn, Function.comp_def]
    · exact Finset.sum_congr rfl fun v _ => by simp
  have h3 : (lam.caps.map fun a => a.u.dn).sum = ∑ e, if Crossing Q G e then sneF Q G e else 0 := by
    rw [(hc.map _).sum_eq, capsOf, List.map_map]
    have : ∀ l : List (Fin G.E), ((l.filter fun e => decide (Crossing Q G e)).map ((fun a : Action => a.u.dn) ∘ capOf rk Q G)).sum =
        (l.map fun e => if Crossing Q G e then sneF Q G e else 0).sum := by
      intro l
      induction l with
      | nil => rfl
      | cons e l ih =>
        have key : (capOf rk Q G e).u.dn = sneF Q G e := by
          have := (B.capLetters_spec Q.ph.rev (sneF Q G e) (G.edge e).pe (by unfold sneF; have := hG.lab e; split <;> omega)).1
          exact this
        by_cases he : Crossing Q G e
        · rw [List.filter_cons_of_pos (by simpa using he), List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, if_pos he, Function.comp, key]
        · rw [List.filter_cons_of_neg (by simpa using he), List.map_cons, List.sum_cons, ih, if_neg he, zero_add]
    rw [this, ← List.ofFn_eq_map, List.sum_ofFn]
  have h4 : sumDn lam.acts = sumDn (lam.acts.filter fun a => a.kind ≠ .cap) + (lam.caps.map fun a => a.u.dn).sum := by
    unfold sumDn Record.caps
    induction lam.acts with
    | nil => rfl
    | cons a l ih => by_cases hk : a.kind = .cap <;> simp [List.filter_cons, hk] at ih ⊢ <;> omega
  have e1 : netCount Q lam = ∑ i, pinSign (ev i) + sSrc Q G := by unfold netCount; rw [h4, h3, h1, h2]; ring
  have a1 : |∑ i, pinSign (ev i)| ≤ (B.nPin ev : ℤ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    unfold B.nPin; rw [Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun i _ => (free_units _ ((weight_ne h).1 i)).2.2.2
  have a2 : |sSrc Q G| ≤ (nSrc Q G : ℤ) := by
    unfold sSrc nSrc
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_le_sum fun v _ => ?_
    by_cases hv : (G.node v).In Q
    swap
    · simp [hv]
    cases h4 : G.node v with
    | station => simp [Node.src]
    | phys x u a a' s c =>
      rw [h4] at hv
      rcases hG.src v _ _ _ _ _ _ h4 with h5 | h5 | h5 <;> subst h5 <;> simp only [Node.src] <;> split_ifs <;> simp_all
  have := abs_add_le (∑ i, pinSign (ev i)) (sSrc Q G)
  rw [← e1] at this
  have e2 := Int.abs_eq_natAbs (netCount Q lam)
  omega

/-! ## bounds -/
theorem phi_boundF {ε : ℝ} {Φ : MPot} (hΦ : PotOkM ε Φ) (h0 : 0 ≤ ε) {Q : Box} (hl : 1 ≤ Q.len) (ext : ExtM) (m : Marks) (h : History) :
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

open Classical in
theorem edgeX_leF {Q : Box} {G : Graph} (hG : FH.GraphOk Q G) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) : edgeX Q 1 G (fun _ => b) ≤ ∑ e, if Full Q G e then (24 : ℝ) else 0 := by
  unfold edgeX
  refine Finset.sum_le_sum fun e _ => ?_
  by_cases he : Full Q G e
  swap
  · simp [he]
  simp only [he, if_true]
  obtain ⟨e1, e2, e3, e4⟩ := hG.ends e
  have hn : |((G.edge e).ne : ℝ)| ≤ 1 := by rcases hG.lab e with h | h | h <;> rw [h] <;> norm_num
  have hη : (η : ℝ) = 1 / 200 := rfl
  rw [hη] at e3 e4
  have e3 := abs_le.1 e3; have e4 := abs_le.1 e4
  have loc : |(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| ≤ 1 ∧ |(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| ≤ 1 ∧
      |(G.edge e).hd₀.2 - (G.edge e).tl₀.2| ≤ 1 := by
    rw [e1, e2]
    rcases hG.kind e with ⟨h1, h2, -⟩ | ⟨h1, j, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, by rw [h2]; simp⟩ <;> unfold adjacent at h1 <;> simp only [abs_le] <;> omega
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      have f := fun x : ℝ => And.intro (Int.floor_le x) (And.intro (Int.lt_floor_add_one x) (And.intro (Int.le_ceil x) (Int.ceil_lt_add_one x)))
      obtain ⟨a1, a2, a3, a4⟩ := f (G.edge e).hd₀.2
      obtain ⟨b1, b2, b3, b4⟩ := f (G.edge e).tl₀.2
      rcases h2 with (h2 | h2) | (h2 | h2) <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨l1, l2, l3⟩ := loc
  have l3 := abs_le.1 l3
  have d1 : |(((G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1 : ℤ) : ℝ)| ≤ 8 := by
    have : (|(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| : ℝ) ≤ 1 := by exact_mod_cast l1
    push_cast; linarith
  have d2 : |(((G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2 : ℤ) : ℝ)| ≤ 8 := by
    have : (|(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| : ℝ) ≤ 1 := by exact_mod_cast l2
    push_cast; linarith
  have d3 : |(G.node (G.edge e).hd).time - (G.node (G.edge e).tl).time| ≤ 8 := by rw [abs_le]; constructor <;> linarith
  have p : ∀ {x : ℝ} (i : Fin 3), |x| ≤ 8 → |x * b i| ≤ 8 := fun i hx => by
    rw [abs_mul]
    calc _ ≤ 8 * 1 := mul_le_mul hx ((BR.abs_le_n3 b i).trans hb) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  calc _ ≤ 1 * ((8 : ℝ) + 8 + 8) :=
        mul_le_mul hn ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (p 0 d1) (p 1 d2))) (p 2 d3))) (abs_nonneg _) zero_le_one
    _ = _ := by norm_num

/-- the kernel with a graph, if every history that counts has `g^{pins} ≤ e^{-L}` -/
theorem ZG_leF {P : Params} {Cμ : ℝ} (hS : B.Stand Cμ P) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} (hb : n3 b ≤ 1) {Φ : MPot} (hΦ : PotOkM P.ε₀ Φ) {Q : Box} (hl : 1 ≤ Q.len)
    (ext : ExtM) (lam : Record) (G : Graph) {L : ℝ} (hL : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight P g b (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev ≠ 0 → g ^ (B.nPin ev + nSrc Q G) ≤ Real.exp (-L)) {f : FreeList → ℝ≥0∞} (hf : ∀ x, f x ≤ 1) :
    ZG P g b Φ ext Q lam G f ≤ er (Real.exp (BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => b) - L + 1056 * P.τ * Q.vol)) := by
  unfold ZG
  have k := BR.kernelF_le (P := P) (g := g) (Ψ := PhiOnM Φ Q ext G.marks) (Q := Q) (w := lam.wlo) (w' := lam.whi) (pres := presG Q lam G) (f := f) hb
    (c := er (g ^ nSrc Q G * Real.exp (edgeX Q 1 G fun _ => b))) (A := BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => b) - L) ENNReal.ofReal_ne_top ?_
  · refine le_trans k ?_
    calc _ ≤ er (Real.exp (BR.cV P Cμ * Q.vol + edgeX Q 1 G (fun _ => b) - L + 1056 * P.τ * Q.vol)) * 1 := mul_le_mul_left' (BR.EPi_le_one P b Q hf) _
      _ = _ := mul_one _
  intro n ts ev
  by_cases hw : weight P g b (PhiOnM Φ Q ext G.marks) Q lam.wlo lam.whi (presG Q lam G) ts ev = 0
  · rw [hw, mul_zero]; exact zero_le _
  have h1 := BR.weight_leF hS hg hb (phi_boundF hΦ hS.1 hl ext G.marks) lam.wlo lam.whi (presG Q lam G) ts ev
  refine (mul_le_mul_left' h1 _).trans ?_
  have p0 : 0 ≤ ∏ i, B.okRate P b Q (ev i) := Finset.prod_nonneg fun i _ => BR.okRate_nonneg _ _ _ _
  simp only [er]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul p0]
  refine ENNReal.ofReal_le_ofReal ?_
  have := hL n ts ev hw
  rw [pow_add] at this
  calc _ = (∏ i, B.okRate P b Q (ev i)) * ((g ^ B.nPin ev * g ^ nSrc Q G) * (Real.exp (edgeX Q 1 G fun _ => b) * Real.exp (BR.cV P Cμ * Q.vol))) := by ring
    _ ≤ (∏ i, B.okRate P b Q (ev i)) * (Real.exp (-L) * (Real.exp (edgeX Q 1 G fun _ => b) * Real.exp (BR.cV P Cμ * Q.vol))) := by gcongr
    _ = _ := by rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring

theorem prob_le_oneF (rk : RankRule) (P : Params) (H : ℝ≥0∞) (F : Flag) (h : MHist) : F.prob rk P H h ≤ 1 := by
  unfold Flag.prob
  have : ∀ n, (1 - F.padm rk P H h) ^ n ≤ 1 := fun n => pow_le_one₀ (zero_le _) tsub_le_self
  simp only
  split
  · split <;> simp
  · exact this _
  · split
    · exact le_rfl
    · exact this _
theorem gOf_nn (H : ℝ≥0∞) : 0 ≤ gOf H ∧ gOf H ≤ 1 := by
  unfold gOf; split
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by have := ENNReal.toReal_nonneg (a := H); linarith)⟩
theorem logZ_exp (x : ℝ) : logZ (er (Real.exp x)) = (x : EReal) := by
  unfold logZ
  rw [if_neg (by simpa using Real.exp_pos x), if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Lemma B.8, (B16)** -/
theorem B_8_proof (rk : RankRule) (X : Fixd) (hX : FixOk X) : Need_B_8 rk X := by
  have t0 := X.P₀.hτ
  have hC := hX.pos.2.2.2.2.2.2.2.1
  set K := BR.cV X.P₀ X.Cst + 1056 * X.P₀.τ + 1 with hK
  have K0 : 0 < K := by unfold BR.cV at hK; rw [hK]; positivity
  refine ⟨K * 16641, by positivity, max 25 X.Cst, fun c w Cb hS hD hΛ hb hw => ?_⟩
  have L25 : 25 ≤ c.Λ := (le_max_left _ _).trans hΛ
  have LC : X.Cst ≤ c.Λ := (le_max_right _ _).trans hΛ
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := hS.par
  have e1 : c.P.ε₀ * (1 + 4 * c.Λ ^ 2) ≤ 1 := by
    have h := Real.add_one_le_exp (4 * c.Λ ^ 2)
    calc _ ≤ Real.exp (-(4 * c.Λ ^ 2)) * Real.exp (4 * c.Λ ^ 2) := mul_le_mul p5 (by linarith) (by positivity) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; simp
  have eC : X.Cst * c.P.ε₀ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right (show X.Cst ≤ 1 + 4 * c.Λ ^ 2 by nlinarith) p4]
  have hν := abs_le_of_sq_le_sq' (show (c.P.ν - 1) ^ 2 ≤ 1 ^ 2 by rw [← sq_abs]; linarith [hS.std.2.1]) zero_le_one
  have st : B.Stand X.Cst c.P := ⟨p4, by nlinarith, hS.std.1, by linarith [hν.1], by linarith [hν.2]⟩
  have hτ : c.P.τ = X.P₀.τ := hS.same.1
  have hlen : 1 ≤ w.Q.len := by rw [hw.cube.1.2.2.2, hw.cube.2]; exact hD
  have v0 : 0 ≤ w.Q.vol := by unfold Box.vol; have := w.Q.hlen; positivity
  have vol : w.Q.vol ≤ 16641 * c.D ^ 3 := by
    have a := (abs_le.1 hw.cube.1.2.2.1).2
    rw [hw.cube.2] at a
    norm_num [b₀] at a
    have a' : (w.Q.L1 : ℝ) ≤ 129 * c.D := by linarith
    unfold Box.vol; rw [← hw.cube.1.2.1, hw.cube.1.2.2.2, hw.cube.2]
    have l0 : (0 : ℝ) ≤ w.Q.L1 := Nat.cast_nonneg _
    have := mul_le_mul a' a' l0 (by linarith)
    nlinarith
  -- reward
  have rew : (w.Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum ≤ w.Q.vol := by
    have r1 : 1 ≤ c.r₀ := le_trans (Real.one_le_exp (by positivity)) p3
    have dl : c.D ^ (-c.P.δ) ≤ 1 := by
      have : 0 ≤ c.P.δ := by have := hX.g11.1; have h := hS.same; unfold Params.δ; rw [h.2.2.1]; linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
    have v0 := v0
    have h := BR.pack (Finset.univ : Finset (Fin w.Fl.length)) (fun i => (w.Fl.get i).x) (fun i => 16 * (w.Fl.get i).r) (fun _ => 1) (B.boxSet w.Q) (fun _ => 1)
      (fun i _ => by have := (hw.flags.scale _ (w.Fl.get_mem i)).1; linarith)
      (fun i _ j _ hne => by
        have hd := hw.flags.disj
        rw [List.pairwise_iff_get] at hd
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hd i j h'
        · exact (hd j i h').symm)
      (fun i _ => hw.flags.inside _ (w.Fl.get_mem i)) (fun _ _ _ _ => le_rfl)
    simp only [one_mul, lintegral_one, Measure.restrict_apply_univ, BR.boxSet_vol] at h
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := (hw.flags.scale _ (w.Fl.get_mem i)).1; have : 0 ≤ (w.Fl.get i).r := by linarith
                                                      positivity), ENNReal.ofReal_le_ofReal_iff v0] at h
    rw [show (w.Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum = ∑ i : Fin w.Fl.length, (w.Fl.get i).rho * (w.Fl.get i).r ^ (3 / 2 : ℝ) by
      rw [← List.sum_ofFn]; congr 1; conv_lhs => rw [← List.ofFn_get w.Fl]
      rw [List.map_ofFn]; rfl]
    refine (Finset.sum_le_sum fun i _ => ?_).trans h
    have q1 := (hw.flags.scale _ (w.Fl.get_mem i)).1
    obtain ⟨q2, q3⟩ := hw.flags.coef _ (w.Fl.get_mem i)
    have q4 : 1 ≤ (w.Fl.get i).r := by linarith
    have q5 := BR.r32_le q4
    have q6 : 0 ≤ (w.Fl.get i).r ^ 3 := by positivity
    calc _ ≤ 2 * (w.Fl.get i).r ^ 3 := mul_le_mul (by linarith) q5 (by positivity) (by norm_num)
      _ ≤ _ := by nlinarith
  have dl : c.D ^ (-c.P.δ) ≤ 1 := by
    have : 0 ≤ c.P.δ := by have := hX.g11.1; have h := hS.same; unfold Params.δ; rw [h.2.2.1]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hD (by linarith)
  have edg := edgeX_leF hw.graph.toGraphOk hb
  have chg : (∑ e, if Full w.Q w.G e then (24 : ℝ) else 0) ≤ ∑ e, if Full w.Q w.G e then (w.G.edge e).charge else 0 := by
    refine Finset.sum_le_sum fun e _ => ?_
    split
    · linarith [hw.ch e]
    · exact le_rfl
  obtain ⟨g0, g1⟩ := gOf_nn c.Hact
  -- the mass, given `L`
  have main : ∀ L : ℝ, (∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) ts ev ≠ 0 → c.g ^ (B.nPin ev + nSrc w.Q w.G) ≤ Real.exp (-L)) →
      logZ (w.free1.mass rk c fun _ => 1) ≤ ((K * 16641 * c.D ^ 3 - L : ℝ) : EReal) := by
    intro L hL
    rw [← logZ_exp]
    refine logZ_mono ?_
    unfold Wit.mass Zw Wit.free1
    refine (mul_le_mul_left' (ZG_leF st g0 hb hS.c11 hlen w.ext w.wall w.G hL fun x => ?_) _).trans ?_
    · simp only [mul_one]
      exact BR.prod_le_one' _ fun F => prob_le_oneF rk _ _ F _
    rw [er, er, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have : BR.cV c.P X.Cst = BR.cV X.P₀ X.Cst := by unfold BR.cV; rw [hτ]
    rw [this, hτ]
    have k1 : K * w.Q.vol ≤ K * (16641 * c.D ^ 3) := mul_le_mul_of_nonneg_left vol K0.le
    have k2 : K * w.Q.vol = BR.cV X.P₀ X.Cst * w.Q.vol + 1056 * X.P₀.τ * w.Q.vol + w.Q.vol := by rw [hK]; ring
    linarith
  by_cases ha : w.adm = true
  swap
  · rw [if_neg ha, add_zero]
    have := main 0 fun n ts ev _ => by rw [neg_zero, Real.exp_zero]; exact pow_le_one₀ g0 g1
    simpa using this
  rw [if_pos ha]
  have hwl := hw.wall
  rw [if_pos ha] at hwl
  obtain ⟨⟨wf, ad, -⟩, hc⟩ := hwl
  have pg : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
      weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext w.G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall w.G) ts ev ≠ 0 → w.m.natAbs ≤ B.nPin ev + nSrc w.Q w.G :=
    fun n ts ev h => pins_ge hw.graph.toGraphOk hc ad (fun a h => (wf a h).1) h
  by_cases hm : w.m = 0
  · have := main 0 fun n ts ev _ => by rw [neg_zero, Real.exp_zero]; exact pow_le_one₀ g0 g1
    rw [hm]; simpa [Hm] using this
  by_cases hH : c.Hact = ⊤
  · -- `H_act = ∞`, `m ≠ 0`: every weight vanishes
    have gz : c.g = 0 := by unfold Case.g gOf; rw [if_pos hH]
    have := main (K * 16641 * c.D ^ 3)
    have z : w.free1.mass rk c (fun _ => 1) = 0 := by
      by_contra hne
      have ub : ∀ L : ℝ, logZ (w.free1.mass rk c fun _ => 1) ≤ ((K * 16641 * c.D ^ 3 - L : ℝ) : EReal) := fun L => main L fun n ts ev h => by
        have := pg n ts ev h
        rw [gz, zero_pow (by have := Int.natAbs_pos.2 hm; omega)]; exact (Real.exp_pos _).le
      have fin : w.free1.mass rk c (fun _ => 1) ≠ ⊤ := fun h => by
        have := ub 0; rw [h, show logZ ⊤ = ⊤ by simp [logZ], top_le_iff] at this; exact EReal.coe_ne_top _ this
      have := ub (K * 16641 * c.D ^ 3 - Real.log (w.free1.mass rk c fun _ => 1).toReal + 1)
      unfold logZ at this; rw [if_neg hne, if_neg fin, EReal.coe_le_coe_iff] at this
      linarith
    rw [z]; unfold logZ; simp
  · have e : (Hm c.Hact w.m : EReal) = ((c.Hact.toReal * w.m.natAbs : ℝ) : EReal) := by
      have h1 : Hm c.Hact w.m = ENNReal.ofReal (c.Hact.toReal * w.m.natAbs) := by
        unfold Hm; rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hH, ENNReal.ofReal_natCast]
      rw [h1, EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
    have := main (c.Hact.toReal * w.m.natAbs) fun n ts ev h => by
      refine (pow_le_pow_of_le_one g0 g1 (pg n ts ev h)).trans (le_of_eq ?_)
      unfold gOf; rw [if_neg hH, ← Real.exp_nat_mul]; congr 1; ring
    rw [e]
    refine (add_le_add_right this _).trans (le_of_eq ?_)
    rw [← EReal.coe_add]; congr 1; ring
end FH.U
#print axioms FH.U.B_8_proof
