/-
FH.PB_Out: preparations for "the prefix is the output of Part C" on the definite path model `pmB` (FH.PB_Pref).
Source rule: `GraphW` is the graph of B.D3 with the rule of the text (`ς ∈ {0, ±1}` at any matrix unit, as `FH.BR.GraphOkW`), `LC2` is (LC) for these graphs, `C10T2` is C.10 for the prefix with `LC2`; `sSrc_le`: the only fact on sources used in B.5 and B.10.
PROVED here: sums over the functions of a stage on the abstract path model (`new_sum`, `old_sum`, `lam_two`); how a torus history shows a history of Part G in a set of cells (`Shw`), locality and shifts (`shw_eq`, `agr_shift`).
The prefix and `PrefOut2` are in FH.PB_Pref. No axioms, no `sorry`.
-/
import FH.PB_F0
import FH.PA_Pref
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section

/-! ## the source rule of the text -/
namespace FHGR.U
open FHG
open FH (Box Record Admitted netCount pinMove η Letter)
/-- graph of B.D3 with the source rule of l. 511: any matrix unit may carry a source `0, ±1` -/
structure GraphW (Q : Box) (G : Graph) : Prop where
  lab : ∀ e, (G.edge e).ne = -1 ∨ (G.edge e).ne = 0 ∨ (G.edge e).ne = 1
  kind : ∀ e, EdgeKind (G.edge e).tl₀ (G.edge e).hd₀
  ends : ∀ e, (G.node (G.edge e).tl).site = (G.edge e).tl₀.1 ∧ (G.node (G.edge e).hd).site = (G.edge e).hd₀.1 ∧
    |(G.node (G.edge e).tl).time - (G.edge e).tl₀.2| ≤ 1 + η / 2 ∧ |(G.node (G.edge e).hd).time - (G.edge e).hd₀.2| ≤ 1 + η / 2
  srcW : ∀ v, (G.node v).src = 0 ∨ (G.node v).src = 1 ∨ (G.node v).src = -1
  inc : ∀ v, (G.node v).isPhys = true → ∃ e, (G.edge e).tl = v ∨ (G.edge e).hd = v
  cap : ∀ v x u a a' s j, G.node v = .phys x u a a' s (some j) → s = 0 ∧ ∃! e, (G.edge e).tl = v ∨ (G.edge e).hd = v
  dist : ∀ v v', v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true → (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time
  rule : ∀ v, (G.node v).In Q → LocalRule G v
  noiso : NoIso G
  base : FHGR.CapBase G
  hist : Hist G
theorem GraphOk.weak {Q : Box} {G : Graph} (h : GraphOk Q G) : GraphW Q G := by
  refine ⟨h.lab, h.kind, h.ends, fun v => ?_, h.inc, h.cap, h.dist, h.rule, h.noiso, h.base, h.hist⟩
  cases h4 : G.node v with
  | station => left; rfl
  | phys x u a a' s c =>
    exact h.src v _ _ _ _ _ _ h4
/-- R5: with the source rule of the text in the base file the two notions agree -/
theorem GraphW.ok {Q : Box} {G : Graph} (h : GraphW Q G) : GraphOk Q G :=
  ⟨⟨h.lab, h.kind, h.ends, fun v x u a a' s b h4 => by have := h.srcW v; rwa [h4] at this, h.inc, h.cap, h.dist, h.rule⟩, h.noiso, h.base, h.hist⟩
/-- **what B.5(1) and B.10 use of the source rule** (FH.B_Count l. 190, FH.U_B8 `pins_ge`): the sum of the sources in `Q` is at most their number. It holds with the rule of the text -/
theorem sSrc_le {Q : Box} {G : Graph} (h : GraphW Q G) : |sSrc Q G| ≤ (nSrc Q G : ℤ) := by
  classical
  unfold sSrc nSrc
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_le_sum fun v _ => ?_
  by_cases hv : (G.node v).In Q
  swap
  · simp [hv]
  rcases h.srcW v with e | e | e <;> simp [hv, e]
variable [Item3]
/-- (LC_j) for the graphs of the text -/
def LC2 (rk : RankRule) (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (j : ℕ) (g Ccl ccl Clow : ℝ) : Prop :=
  let P := prm M F q μ m
  ∀ (Q : Box) (lam : Record) (ext : ExtM), Q.IsCube → Rj F q j ≤ Q.s → Q.s ≤ 2 * Rj F q j → Admitted P (Hof g) Q lam →
    (∀ a ∈ lam.acts, a.kind = .half) → ExtOk ext Q lam →
    (∀ (G : Graph) (Fl : List Flag), GraphW Q G → (∀ e, Full Q G e) → (∀ v, Q.gdeep (pt (G.node v)) (Q.s / 6)) →
      FlagsOk P q.r₀ Q.s Q Fl → (∀ f ∈ Fl, Q.gdeep f.x (Q.s / 6)) →
      ZG P g 0 (M.pref F q μ j Fld.zero g) ext Q lam G (fun fl => (Fl.map fun f => f.prob rk P (Hof g) ⟨Q, lam, G, fl, false⟩).prod) ≤
        er (Real.exp (Ccl * G.E - ccl * (Fl.map fun f => f.r ^ (3 / 2 : ℝ)).sum)) * Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam) ∧
    er (Real.exp (-(Clow * Q.s ^ 3))) * er g ^ (netCount Q lam).natAbs ≤ Zo P g 0 (M.pref F q μ j Fld.zero g) ext Q lam
theorem LC2.lc {rk M F q μ m j g Ccl ccl Clow} (h : LC2 rk M F q μ m j g Ccl ccl Clow) : LC rk M F q μ m j g Ccl ccl Clow := fun Q lam ext a b c d e f =>
  ⟨fun G Fl hG => (h Q lam ext a b c d e f).1 G Fl hG.weak, (h Q lam ext a b c d e f).2⟩
/-- C.10 for the prefix of Part G with `LC2` -/
def C10T2 (rk : RankRule) (M : Model) : Prop := ∀ Clow > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ C17c : ℝ, ∃ cs : ℝ → ℝ → ℝ → ℝ → ℝ, (∀ a b c d, 0 < cs a b c d) ∧
  ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ μ m (D : ℝ) (i : ℕ) (g : ℝ) (y : Fld), 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → 0 ≤ g → g ≤ 1 →
    y.nm ≤ cs q.Df q.Λ q.r₀ q.ε₀ / Rj F q i ^ 10 → (∀ k ≤ i, LC2 rk M F q μ m k g (q.Λ + 1) 1 Clow) → C17 M F q C17c μ i y g
theorem C10T_two {rk M} (h : W.C10T rk M) : C10T2 rk M := fun Cl hCl F hF hτ => by
  obtain ⟨a, cs, b, t, h⟩ := h Cl hCl F hF hτ
  exact ⟨a, cs, b, t, fun q hq μ m D i g y h1 h2 h3 h4 h5 h6 h7 => h q hq μ m D i g y h1 h2 h3 h4 h5 h6 fun k hk => (h7 k hk).lc⟩
end FHGR.U

namespace FH.PB
open FH.C FH.HI FH.PA
open FHG hiding Fld C17

/-! ## sums over the functions of a stage -/
section sums
variable {P : PM} {g : ℝ} {agree : Finset P.Cell → P.Hist → P.Hist → Prop} {c : Cst} {R₀ : ℝ} {F₀ : Fam P g}
theorem lam_two {c : Cst} (hc : c.Ok) {R₀ : ℝ} (h1 : 1 ≤ R₀) (i : ℕ) : c.Rj R₀ i ^ c.ν + 200 * Real.log (2 * c.Rj R₀ i) ≤ c.lam R₀ i * 2 ^ i := by
  have hϱ : 1 ≤ c.ϱ := by linarith [hc.r.1]
  have R0 : 0 < R₀ := by linarith
  have rr : ∀ k, 1 ≤ c.Rj R₀ k := fun k => one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hϱ)
  have a : c.Rj R₀ i ^ c.ν ≤ R₀ ^ c.ν * 2 ^ i := by
    unfold Cst.Rj
    rw [Real.mul_rpow R0.le (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul (by linarith), mul_comm (i : ℝ), Real.rpow_mul (by linarith), Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hc.n.2.1.le.trans ?_) _) (by positivity)
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  let f : ℕ → ℝ := fun k => c.CP * Real.log (2 * c.Rj R₀ (i + k)) / 2 ^ (i + k)
  have f0 : ∀ k, 0 ≤ f k := fun k => by
    have := Real.log_nonneg (show 1 ≤ 2 * c.Rj R₀ (i + k) by linarith [rr (i + k)]); have := hc.P; positivity
  have sm : Summable f := by
    have g1 : Summable fun n : ℕ => (n : ℝ) * (1 / 2) ^ n := by simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
    have g0 : Summable fun n : ℕ => (1 / 2 : ℝ) ^ n := summable_geometric_of_lt_one (by norm_num) (by norm_num)
    have g2 := ((g0.mul_left (c.CP * Real.log (2 * R₀))).add (g1.mul_left (c.CP * Real.log c.ϱ)))
    have g3 := (summable_nat_add_iff i).2 g2
    refine g3.congr fun k => ?_
    simp only [f]
    have : Real.log (2 * c.Rj R₀ (i + k)) = Real.log (2 * R₀) + (i + k : ℕ) * Real.log c.ϱ := by
      unfold Cst.Rj; rw [← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    rw [this, add_comm k i, one_div, inv_pow]; field_simp
  have b := sm.le_tsum 0 fun k _ => f0 k
  have b' : 200 * Real.log (2 * c.Rj R₀ i) ≤ (∑' k, f k) * 2 ^ i := by
    have l0 := Real.log_nonneg (show 1 ≤ 2 * c.Rj R₀ i by linarith [rr i])
    have e : f 0 * 2 ^ i = c.CP * Real.log (2 * c.Rj R₀ i) := by simp only [f, add_zero]; field_simp
    calc 200 * Real.log (2 * c.Rj R₀ i) ≤ c.CP * Real.log (2 * c.Rj R₀ i) := mul_le_mul_of_nonneg_right hc.P l0
      _ = f 0 * 2 ^ i := e.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
  show _ ≤ (1 + R₀ ^ c.ν + ∑' k, f k) * 2 ^ i
  have : (0:ℝ) < 2 ^ i := by positivity
  nlinarith
/-- the new functions at a fixed cell -/
theorem new_sum {i : ℕ} (p1 : FH.BR.Pre agree c R₀ (i + 1) (stage c R₀ F₀ (i + 1)).1 (stage c R₀ F₀ (i + 1)).2) (z : P.Cell) : open Classical in
    ∑' a : (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).ι, (if z ∈ (Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).sup a then
      supN (c.del R₀ (i + 1)) ((Vpot (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i).val a) else 0) ≤ er (c.C4 * c.Rj R₀ i ^ 9 * Real.exp (-(c.lam R₀ i * 2 ^ i))) := by
  classical
  set U := (stage c R₀ F₀ i).1
  set V := Vpot U (stage c R₀ F₀ i).2 (c.Rj R₀ i) (2 ^ i) i
  have C17' : FH.C.C17 c R₀ (i + 1) (U.add V) := p1.c17
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have h := C17' i (Nat.lt_succ_self i) z ((T.filter fun a => z ∈ V.sup a).map ⟨Sum.inr, Sum.inr_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨rfl, (Finset.mem_filter.1 hb).2⟩)
  rw [Finset.sum_map] at h
  rw [← Finset.sum_filter]
  exact h
/-- the old functions at a fixed cell -/
theorem old_sum (hc : c.Ok) (hR : 1 ≤ R₀) {i : ℕ} (p0 : FH.BR.Pre agree c R₀ i (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2) (z : P.Cell) : open Classical in
    ∑' a : (stage c R₀ F₀ i).1.ι, (if z ∈ (stage c R₀ F₀ i).1.sup a then supN (c.del R₀ (i + 1)) ((stage c R₀ F₀ i).1.val a) else 0) ≠ ⊤ := by
  classical
  set U := (stage c R₀ F₀ i).1
  have le : ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≤
      ∑ k ∈ Finset.range i, er (c.C4 * c.Rj R₀ k ^ 9 * Real.exp (-(c.lam R₀ k * 2 ^ k))) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range i) (g := U.gen)
      (fun a _ => Finset.mem_range.2 (p0.pot a).1)]
    refine Finset.sum_le_sum fun k hk => le_trans (Finset.sum_le_sum fun a ha => ?_) (p0.c17 k (Finset.mem_range.1 hk) z ((T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = k)
      fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩)
    have dk : c.del R₀ (i + 1) ≤ c.del R₀ (k + 1) := by
      have mono : ∀ n, c.del R₀ (k + 1 + n) ≤ c.del R₀ (k + 1) := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (FH.BR.del_anti hc hR (k + 1 + n)).trans ih
      have := mono (i - k); rwa [show k + 1 + (i - k) = i + 1 by have := Finset.mem_range.1 hk; omega] at this
    exact iSup_mono fun w => iSup_mono fun G => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans dk⟩ le_rfl
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) le
/-- all functions with nonempty support -/
theorem all_sum {ι : Type*} (sup : ι → Finset P.Cell) (N : ι → ℝ≥0∞) : open Classical in ∑' a, (if (sup a).Nonempty then N a else 0) ≤ ∑ z, ∑' a, (if z ∈ sup a then N a else 0) := by
  classical
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine ENNReal.tsum_le_tsum fun a => ?_
  split_ifs with h
  · obtain ⟨z, hz⟩ := h
    exact le_trans (le_of_eq (if_pos hz).symm) (Finset.single_le_sum (f := fun z => if z ∈ sup a then N a else 0) (fun _ _ => zero_le _) (Finset.mem_univ z))
  · exact zero_le _
end sums

/-! ## histories of Part G on the torus, seen in a set of cells -/
section shift
open FH (runUnits run chron wordAt AgreeOn History Timed Unit1 shiftCells cellTime Word)
lemma app_shift (a : Site) (u : Unit1) (w : Word) : (u.shift a).app (fun x => w (x.1 - a.1, x.2 - a.2)) = (u.app w).map fun w' x => w' (x.1 - a.1, x.2 - a.2) := by
  unfold Unit1.app Unit1.shift
  simp only [add_sub_cancel_right]
  split_ifs with h
  · simp only [Option.map_some, Option.some.injEq]
    funext x
    by_cases e : x = (u.x.1 + a.1, u.x.2 + a.2)
    · subst e; rw [Function.update_self]; have e2 : ((u.x.1 + a.1 - a.1, u.x.2 + a.2 - a.2) : Site) = u.x := by ext <;> simp
      exact (congrArg (Function.update w u.x u.a') e2 |>.trans (Function.update_self (f := w) u.x u.a')).symm
    · rw [Function.update_of_ne e, Function.update_of_ne]
      intro e'; apply e; rw [← e']; ext <;> simp
  · rfl
lemma runU_shift (a : Site) : ∀ (us : List Unit1) (w : Word), runUnits (us.map (Unit1.shift a)) (fun x => w (x.1 - a.1, x.2 - a.2)) = (runUnits us w).map fun w' x => w' (x.1 - a.1, x.2 - a.2)
  | [], w => rfl
  | u :: us, w => by
    simp only [List.map_cons, runUnits, app_shift]
    cases h : u.app w with
    | none => rfl
    | some w' => simpa using runU_shift a us w'
def tsh (a : Site) (j : ℤ) (b : Timed) : Timed := ⟨b.t + j, b.us.map (Unit1.shift a), b.pin⟩
lemma run_shift (a : Site) (j : ℤ) : ∀ (l : List Timed) (w : Word), run (l.map (tsh a j)) (fun x => w (x.1 - a.1, x.2 - a.2)) = (run l w).map fun w' x => w' (x.1 - a.1, x.2 - a.2)
  | [], w => rfl
  | b :: l, w => by
    simp only [List.map_cons, run, tsh, runU_shift]
    cases h : runUnits b.us w with
    | none => rfl
    | some w' => simpa using run_shift a j l w'
lemma chron_shift (a : Site) (j : ℤ) (l : List Timed) : chron (l.map (tsh a j)) = (chron l).map (tsh a j) := by
  unfold chron
  rw [List.map_mergeSort]
  intro x _ y _; simp [tsh]
lemma wordAt_shift (a : Site) (j : ℤ) (h : History) (t : ℝ) (x : Site) : wordAt (h.shift a j).w (h.shift a j).acts (t + j) (x.1 + a.1, x.2 + a.2) = wordAt h.w h.acts t x := by
  have e : (h.shift a j).acts.filter (fun b => decide (b.t ≤ t + j)) = (h.acts.filter fun b => decide (b.t ≤ t)).map (tsh a j) := by
    show (h.acts.map (tsh a j)).filter _ = _
    rw [List.filter_map]; congr 1; refine List.filter_congr fun b _ => ?_; simp [tsh]
  unfold wordAt
  rw [e, chron_shift]
  show ((run _ (fun x => h.w (x.1 - a.1, x.2 - a.2))).getD fun x => h.w (x.1 - a.1, x.2 - a.2)) _ = _
  rw [run_shift]
  cases run (chron (h.acts.filter fun b => decide (b.t ≤ t))) h.w <;> simp
end shift
section see
open FH (wordAt AgreeOn History Unit1 shiftCells cellTime)
variable {d : ℕ} [NeZero d]
/-- the matrix units at time `t` in the cells `X` -/
def seen (d : ℕ) [NeZero d] (X : Finset Cell) (h : History) (t : ℝ) (v : Pl d × Letter × Letter) : Prop := ∃ b ∈ h.acts, b.t = t ∧ ∃ u ∈ b.us, (u.x, ⌊t⌋) ∈ X ∧ v = (tp d u.x, u.a, u.a')
def seenP (X : Finset Cell) (h : History) (t : ℝ) : Prop := ∃ b ∈ h.acts, b.t = t ∧ b.pin = true ∧ ∃ u ∈ b.us, (u.x, ⌊t⌋) ∈ X
/-- the units at time `t` are a free event -/
def isEv (X : Finset Cell) (h : History) (t : ℝ) (e : EvT d) : Prop := (∀ v, v ∈ uo (Sum.inl e : Ac d) ↔ seen d X h t v) ∧ (isPn (Sum.inl e : Ac d) = true ↔ seenP X h t)
/-- the action `a` occurs at time `t`: a free event, or a prescribed unit where the units do not form a free event -/
def Occ (X : Finset Cell) (h : History) (t : ℝ) : Ac d → Prop
  | .inl e => isEv X h t e
  | .inr p => (¬ ∃ e : EvT d, isEv X h t e) ∧ ∃ v, seen d X h t v ∧ p = ([v], some 0, decide ((0:ℤ) ≠ 0))
/-- the torus history `ω` shows `h` in `X` -/
def Shw {J : ℕ} (X : Finset Cell) (h : History) (ω : HB d J) : Prop := ∀ z ∈ X, ∀ t ∈ cellTime z.2, vl ω.1 (tp d z.1) t = wordAt h.w h.acts t z.1 ∧
  ∀ a : Ac d, (∃ u ∈ uo a, u.1 = tp d z.1) → ((t, a) ∈ acs ω.1 ↔ Occ X h t a)
lemma agr_mem {X : Finset Cell} {h h' : History} (H : AgreeOn X h h') {b} (hb : b ∈ h.acts) {u} (hu : u ∈ b.us) (hX : (u.x, ⌊b.t⌋) ∈ X) : ∃ b' ∈ h'.acts, b'.t = b.t ∧ b'.pin = b.pin ∧ u ∈ b'.us := by
  classical
  have h1 := (H _ hX).2
  have h2 : (b.t, b.us.filter (fun v => v.x = u.x), b.pin) ∈ (h.acts.filter fun a => a.t ∈ cellTime ⌊b.t⌋ ∧ ∃ v ∈ a.us, v.x = u.x).map (fun a => (a.t, a.us.filter (fun v => v.x = u.x), a.pin)) := by
    refine List.mem_map.2 ⟨b, List.mem_filter.2 ⟨hb, ?_⟩, rfl⟩
    simp only [decide_eq_true_eq]
    exact ⟨⟨Int.floor_le _, Int.lt_floor_add_one _⟩, u, hu, rfl⟩
  rw [h1] at h2
  obtain ⟨b', hb', e⟩ := List.mem_map.1 h2
  simp only [Prod.mk.injEq] at e
  refine ⟨b', (List.mem_filter.1 hb').1, e.1, e.2.2, ?_⟩
  have : u ∈ b'.us.filter (fun v => v.x = u.x) := by rw [e.2.1]; exact List.mem_filter.2 ⟨hu, by simp⟩
  exact (List.mem_filter.1 this).1
lemma agr_symm {X : Finset Cell} {h h' : History} (H : AgreeOn X h h') : AgreeOn X h' h := fun z hz => ⟨fun t ht => ((H z hz).1 t ht).symm, (H z hz).2.symm⟩
lemma seen_eq {X : Finset Cell} {h h' : History} (H : AgreeOn X h h') : seen d X h = seen d X h' ∧ seenP X h = seenP X h' := by
  have a : ∀ {h h'}, AgreeOn X h h' → ∀ t v, seen d X h t v → seen d X h' t v := by
    rintro h h' H t v ⟨b, hb, rfl, u, hu, hX, rfl⟩
    obtain ⟨b', c1, c2, c3, c4⟩ := agr_mem H hb hu hX
    exact ⟨b', c1, c2, u, c4, hX, rfl⟩
  have c : ∀ {h h'}, AgreeOn X h h' → ∀ t, seenP X h t → seenP X h' t := by
    rintro h h' H t ⟨b, hb, rfl, hp, u, hu, hX⟩
    obtain ⟨b', c1, c2, c3, c4⟩ := agr_mem H hb hu hX
    exact ⟨b', c1, c2, c3.trans hp, u, c4, hX⟩
  exact ⟨funext fun t => funext fun v => propext ⟨a H t v, a (agr_symm H) t v⟩, funext fun t => propext ⟨c H t, c (agr_symm H) t⟩⟩
lemma shw_eq {J : ℕ} {X : Finset Cell} {h h' : History} (H : AgreeOn X h h') : (Shw X h : HB d J → Prop) = Shw X h' := by
  obtain ⟨e1, e2⟩ := seen_eq (d := d) H
  have o : (Occ X h : ℝ → Ac d → Prop) = Occ X h' := by
    have : (isEv X h : ℝ → EvT d → Prop) = isEv X h' := by unfold isEv; rw [e1, e2]
    funext t a; cases a <;> simp only [Occ, this, e1]
  funext ω; unfold Shw; rw [o]
  exact propext (forall₂_congr fun z hz => forall₂_congr fun t ht => by rw [(H z hz).1 t ht])
lemma agr_shift {X : Finset Cell} {h h' : History} (H : AgreeOn X h h') (a : Site) (j : ℤ) : AgreeOn (shiftCells a j X) (h.shift a j) (h'.shift a j) := by
  classical
  intro z' hz'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
  obtain ⟨h1, h2⟩ := H z hz
  constructor
  · intro t ht
    have e : t = (t - j) + j := by ring
    simp only [cellTime, Set.mem_Ico] at ht; push_cast at ht
    rw [e, wordAt_shift, wordAt_shift]
    exact h1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have key : ∀ h : History, ((h.shift a j).acts.filter fun b => b.t ∈ cellTime (z.2 + j) ∧ ∃ u ∈ b.us, u.x = (z.1.1 + a.1, z.1.2 + a.2)).map (fun b => (b.t, b.us.filter (fun u => u.x = (z.1.1 + a.1, z.1.2 + a.2)), b.pin)) =
        ((h.acts.filter fun b => b.t ∈ cellTime z.2 ∧ ∃ u ∈ b.us, u.x = z.1).map (fun b => (b.t, b.us.filter (fun u => u.x = z.1), b.pin))).map fun p => (p.1 + (j:ℝ), p.2.1.map (Unit1.shift a), p.2.2) := by
      intro h
      show ((h.acts.map (tsh a j)).filter _).map _ = _
      have ux : ∀ u : Unit1, ((u.shift a).x = (z.1.1 + a.1, z.1.2 + a.2)) ↔ u.x = z.1 := fun u => by
        unfold Unit1.shift; rw [Prod.mk.injEq, add_left_inj, add_left_inj, Prod.ext_iff]
      rw [List.filter_map, List.map_map, List.map_map]
      have f : (h.acts.filter ((fun b : FH.Timed => decide (b.t ∈ cellTime (z.2 + j) ∧ ∃ u ∈ b.us, u.x = (z.1.1 + a.1, z.1.2 + a.2))) ∘ tsh a j)) = h.acts.filter fun b => decide (b.t ∈ cellTime z.2 ∧ ∃ u ∈ b.us, u.x = z.1) := by
        refine List.filter_congr fun b _ => ?_
        simp only [Function.comp, decide_eq_decide]
        refine and_congr ?_ ?_
        · simp only [tsh, cellTime, Set.mem_Ico]; push_cast; constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
        · simp only [tsh, List.mem_map]
          constructor
          · rintro ⟨_, ⟨u, hu, rfl⟩, e⟩; exact ⟨u, hu, (ux u).1 e⟩
          · rintro ⟨u, hu, e⟩; exact ⟨_, ⟨u, hu, rfl⟩, (ux u).2 e⟩
      rw [f]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp, tsh, Prod.mk.injEq, and_true, true_and]
      rw [List.filter_map]; congr 1; refine List.filter_congr fun u _ => ?_
      simp only [Function.comp, decide_eq_decide]; exact ux u
    rw [key h, key h', h2]
end see
end FH.PB
#print axioms FHGR.U.sSrc_le
#print axioms FH.PB.lam_two
#print axioms FH.PB.shw_eq
#print axioms FH.PB.agr_shift
