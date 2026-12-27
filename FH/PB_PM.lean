/-
FH.PB_PM: **the path model of Parts A, B, C on the torus `d × d × J`, second version** `pmB`. It replaces `FH.PA.pm`, for which the class of Part C fails (FH.PB_False). Changes:
(1) a history is a CANONICAL list: strictly ordered by (time, name of the action), times in `(0,J)`, simultaneous actions at different sites, prescribed actions are single matrix units. Two histories with the same letters and actions are equal, as "agree" needs;
(2) an edge is a set of markers, one in every refined cell that it meets (one of them is the head and is counted); a wall is plain if no marker of an edge lies in a cell that meets a face. A marker has ONE cell in `PM`, so an edge with two ends as one marker
    cannot satisfy both `Cut.glue` and `Base.plain`;
(3) markers at positive distance from the faces are not in the record; (4) the cubes are those of B.D1 with sides at most a quarter of the periods (for other boxes (C2) with `s³` is false);
(5) the kernel is zero and admission fails for a record that no history has; (6) interior moves are counted per cube (`KiB`).
PROVED: `bgeoB`, `balgB` (two of the groups of clauses of `FH.PB.Mod2`), `splitB` (first clause of `Cut`). Definitions and elementary facts only. No axioms, no `sorry`.
-/
import FH.PA_F0
import FH.PB_Cls
open MeasureTheory FH.C FH.PA
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PB
open FHG (er)

/-! ## histories -/
section hist
variable {d : ℕ} [NeZero d]
instance : Encodable (Ac d) := Encodable.ofCountable _
/-- time, then name -/
def key (a : ℝ × Ac d) : ℝ ×ₗ ℕ := toLex (a.1, Encodable.encode a.2)
/-- the history with a given list of actions -/
def mkH (α : Pl d → Letter) (l : List (ℝ × Ac d)) : Hs d := ⟨⟨l.length, α, fun i => (l.get i).2⟩, fun i => (l.get i).1⟩
open Classical in
def skt (l : List (ℝ × Ac d)) : List (ℝ × Ac d) := l.mergeSort fun a b => decide (key a ≤ key b)
/-- free events, and single matrix units with their source -/
def gd : Ac d → Prop | .inl _ => True | .inr p => ∃ x a a' s, p = ([(x, a, a')], some s, decide (s ≠ 0))
structure Can (J : ℕ) (ω : Hs d) : Prop where
  ord : StrictMono fun i => key (ω.2 i, ω.1.2.2 i)
  tm : ∀ i, 0 < ω.2 i ∧ ω.2 i < J
  gd : ∀ i, gd (ω.1.2.2 i)
  dj : ∀ i j, i ≠ j → ω.2 i = ω.2 j → ∀ u ∈ uo (ω.1.2.2 i), ∀ v ∈ uo (ω.1.2.2 j), u.1 ≠ v.1
variable (d) in
abbrev HB (J : ℕ) := {ω : Hs d // Can J ω}
/-! ## markers -/
/-- a matrix unit with its source; a station; the trace of the edge `nm` in a refined cell, with `true` at its head -/
inductive MkB (d J : ℕ)
  | un (x : Pl d) (u : {u : ℝ // 0 < u ∧ u < J}) (a a' : Letter) (s : ℤ)
  | ps (x : Pl d) (j : Fin J)
  | ed (c : RC d J) (nm : ℕ × Pl d × ℕ) (hd : Bool)
variable {J : ℕ} [NeZero J]
def MkB.cell : MkB d J → RC d J | .un x u .. => cellR (x, u.1) | .ps x j => ((x, tj J ((j : ℕ) - 1)), some 2) | .ed c .. => c
def MkB.isEd : MkB d J → Bool | .ed .. => true | _ => false
def MkB.head : MkB d J → Bool | .ed _ _ h => h | _ => false
def MkB.src : MkB d J → ℤ | .un _ _ _ _ s => s | _ => 0
def MkB.act : MkB d J → Option (ℝ × Ac d) | .un x u a a' s => some (u.1, .inr ([(x, a, a')], some s, decide (s ≠ 0))) | _ => none
def unB (G : Finset (MkB d J)) : List (ℝ × Ac d) := G.toList.filterMap MkB.act
end hist

/-! ## measures, records, kernels -/
section defs
variable {d : ℕ} [NeZero d] (P : Params) (hor : Bool) (J : ℕ) [NeZero J] (g : ℝ)
open Classical in
/-- **`μ_G`** -/
def muB (G : Finset (MkB d J)) : Measure (HB d J) :=
  (((Measure.sum fun c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) => ((volume : Measure (Fin c.1 → ℝ)).restrict (AR.Simp c.1 J)).map fun t =>
      mkH c.2.1 (skt ((List.ofFn fun i => (t i, (Sum.inl (c.2.2 i) : Ac d))) ++ unB G))).restrict {ω | cls J ω}).withDensity
    fun ω => er ((∏ i, am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun _ _ => True))).comap Subtype.val
/-- the trial cubes: B.D1, side at most a quarter of the periods -/
abbrev CbB (d J : ℕ) := {Q : Box // Q.IsCube ∧ 1 ≤ Q.s ∧ 4 * Q.s ≤ d ∧ 4 * Q.s ≤ J ∧ 2 * Q.L1 ≤ d}
abbrev ExB (d J : ℕ) [NeZero d] := (Pl d → Letter) × (Pl d → Letter) × Hs d × Finset (MkB d J)
instance : MeasurableSpace (Finset (MkB d J)) := ⊤
variable {J}
open Classical in
/-- exterior record: words on the base, the word at time 0 and the actions outside, the markers that are not at positive distance inside -/
def extB (Q : Box) (ω : Hs d) (G : Finset (MkB d J)) : ExB d J :=
  (fun x => if inS Q x then vl ω x (md J Q.t0) else .e, fun x => if inS Q x then vm ω x (md J Q.t1) else .e,
   mkH (fun x => if seam Q J x then .e else ω.1.2.1 x) ((acs ω).filter fun a => ¬ inA Q J a), G.filter fun z => ¬ 0 < dep Q z.cell)
/-- the record belongs to a history -/
def Rng (Q : Box) (e : ExB d J) : Prop := ∃ (ω : HB d J) (G : Finset (MkB d J)), extB Q ω.1 G = e
/-- no edge meets a face -/
def plB (Q : Box) (e : ExB d J) : Prop := ∀ z ∈ e.2.2.2, z.isEd = true → z.cell ∉ cls' (d := d) (J := J) Q
open Classical in
/-- **`μ^Q_G(· | e)`** on glued histories -/
def kerB (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) : Measure (HB d J) := if Rng Q e then
  (((Measure.sum fun c : {c : (Σ n : ℕ, (Pl d → Letter) × (Fin n → EvT d)) // (∀ x, ¬ seam Q J x → c.2.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (c.2.2 i) : Ac d), inS Q u.1} =>
      ((volume : Measure (Fin c.1.1 → ℝ)).restrict {t | t ∈ AR.Simp c.1.1 J ∧ ∀ i, inT Q J (t i)}).map fun t =>
        mkH (fun x => if seam Q J x then c.1.2.1 x else e.2.2.1.1.2.1 x) (skt (acs e.2.2.1 ++ (List.ofFn fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) ++ unB G))).restrict
    {ω | Cons ω (fun x t => inS Q x ∧ inT Q J t) ∧ (∀ x, inS Q x → vl ω x (md J Q.t0) = e.1 x ∧ vm ω x (md J Q.t1) = e.2.1 x) ∧ ∀ x, seam Q J x → vl ω x J = ω.1.2.1 x}).withDensity
    fun ω => er ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then am P g (ω.1.2.2 i) else 1) * Real.exp (P.τ * P.μ * ocR J ω fun x t => inS Q x ∧ inT Q J t))).comap Subtype.val else 0
/-- the wall record (B.D4) -/
def rcB (Q : Box) (e : ExB d J) : Record := recT Q J (e.1, e.2.1, e.2.2.1, ∅)
def adB (Q : Box) (e : ExB d J) : Prop := Rng Q e ∧ plB Q e ∧ Admitted P (FHG.Hof g) Q (rcB Q e)
open Classical in
/-- `K_o`: interior moves of a cube; all moves -/
def KiB (Q : CbB d J) (ω : HB d J) : ℕ := (Finset.univ.filter fun i => isMv (ω.1.1.2.2 i) = true ∧ inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i)).card
def KtB (ω : HB d J) : ℕ := (Finset.univ.filter fun i => isMv (ω.1.1.2.2 i) = true).card
/-- two histories agree in a set of cells: letters, and every action with a unit there, as a whole -/
def agB (X : Finset (RC d J)) (ω ω' : HB d J) : Prop := (∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x, t) ∈ X →
  vl ω.1 x t = vl ω'.1 x t ∧ ∀ a : Ac d, (∃ u ∈ uo a, u.1 = x) → ((t, a) ∈ acs ω.1 ↔ (t, a) ∈ acs ω'.1)) ∧ ∀ x : Pl d, cellR (x, (0:ℝ)) ∈ X → ω.1.1.2.1 x = ω'.1.1.2.1 x
variable (d J)
open Classical in
/-- **the path model of Part C on the torus `d × d × J`**; the field `Ko` is not used (FH.PB_Cls) -/
def pmB : PM where
  Cell := RC d J
  dist c c' := dP d J (pos c) (pos c')
  touch c c' := dP d J (pos c) (pos c') ≤ 1 / 2
  Pt := ℝ × ℝ × ℝ
  B := Bl
  bary := baryC
  per := min d J
  Hist := HB d J
  Mk := MkB d J
  mcell := MkB.cell
  isSrc z := z.src ≠ 0
  kE G := (G.filter fun z => z.head = true).card
  mu := muB P J
  w y ω := wT P hor J y ω.1
  Ko _ _ := 0
  pins _ ω := (Finset.univ.filter fun i => isPn (ω.1.1.2.2 i) = true).card
  Cb := CbB d J
  cells Q := cls' Q.1
  side Q := Q.1.s
  depth Q := dep Q.1
  Ext := ExB d J
  ext Q ω := extB Q.1 ω.1
  ker g Q := kerB P g Q.1
  wi Q y ω := wiT Q.1 P hor J y ω.1
  wo Q y ω := woT Q.1 P hor J y ω.1
  net Q e := netCount Q.1 (rcB Q.1 e)
  plain Q := plB Q.1
  adm g Q := adB P g Q.1
  Conv := Cv8
  law c a R := (lawT c a R).comap Subtype.val
  nT g R := ⌈TT P (FHG.Hof g) R ^ 2⌉₊
end defs

/-! ## geometry -/
section geo
lemma cdf_min {p : ℝ} (hp : 0 < p) (x : ℝ) (k : ℤ) : |cdf p x| ≤ |x - p * k| := by
  have h := round_le (x / p) k
  have e : ∀ z : ℤ, x - p * z = p * (x / p - z) := fun z => by field_simp
  unfold cdf; rw [e, e, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
lemma cdf_neg' {p : ℝ} (hp : 0 < p) (x : ℝ) : |cdf p (-x)| ≤ |cdf p x| := by
  refine (cdf_min hp (-x) (-round (x / p))).trans (le_of_eq ?_)
  unfold cdf; rw [← abs_neg]; congr 1; push_cast; ring
lemma cdf_symm {p : ℝ} (hp : 0 < p) (x : ℝ) : |cdf p (-x)| = |cdf p x| := le_antisymm (cdf_neg' hp x) (by have := cdf_neg' hp (-x); rwa [neg_neg] at this)
lemma cdf_tri {p : ℝ} (hp : 0 < p) (x y : ℝ) : |cdf p (x + y)| ≤ |cdf p x| + |cdf p y| := by
  refine (cdf_min hp (x + y) (round (x / p) + round (y / p))).trans (le_trans (le_of_eq ?_) (abs_add_le _ _))
  unfold cdf; congr 1; push_cast; ring
lemma cdf_le {p : ℝ} (hp : 0 < p) (x : ℝ) : |cdf p x| ≤ |x| := by simpa using cdf_min hp x 0
variable {d J : ℕ} [NeZero d] [NeZero J]
lemma dpos : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
lemma dP_symm (p q : ℝ × ℝ × ℝ) : dP d J p q = dP d J q p := by
  have e : ∀ {n : ℕ} [NeZero n] (a b : ℝ), |cdf n (a - b)| = |cdf n (b - a)| := fun {n} _ a b => by rw [← cdf_symm dpos, neg_sub]
  unfold dP; rw [e p.1, e p.2.1, e p.2.2]
lemma dP_tri (p q r : ℝ × ℝ × ℝ) : dP d J p r ≤ dP d J p q + dP d J q r := by
  have e : ∀ {n : ℕ} [NeZero n] (a b c : ℝ), |cdf n (a - c)| ≤ |cdf n (a - b)| + |cdf n (b - c)| := fun {n} _ a b c => by
    have := cdf_tri (p := n) dpos (a - b) (b - c); rwa [sub_add_sub_cancel] at this
  unfold dP
  refine max_le ((e _ q.1 _).trans (add_le_add (le_max_left _ _) (le_max_left _ _))) (max_le ((e _ q.2.1 _).trans (add_le_add ?_ ?_)) ((e _ q.2.2 _).trans (add_le_add ?_ ?_)))
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
lemma dP_self (p : ℝ × ℝ × ℝ) : dP d J p p = 0 := by unfold dP cdf; simp
/-- **the clauses on the geometry of the cells** -/
theorem bgeoB (P : Params) (hor : Bool) : Bgeo (pmB d P hor J) where
  dist0 _ := dP_self _
  symm _ _ := dP_symm _ _
  tri _ _ _ := dP_tri _ _ _
  near x y h := by have h' : dP d J (pos x) (pos y) ≤ 1 / 2 := h
                   show dP d J (pos x) (pos y) ≤ 1; linarith
  ball a ρ hρ := BR.diam_le' (by linarith) fun x hx y hy => by
    have h1 : dP d J (pos x) a ≤ ρ + 1 / 2 := (Finset.mem_filter.1 hx).2
    have h2 : dP d J (pos y) a ≤ ρ + 1 / 2 := (Finset.mem_filter.1 hy).2
    have := dP_tri (d := d) (J := J) (pos x) a (pos y)
    rw [dP_symm a] at this
    show dP d J (pos x) (pos y) ≤ _; linarith
  mono a ρ ρ' h := fun x hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2.trans (by linarith)⟩

/-! ## marks and densities -/
lemma ta_real (hor : Bool) (y : Fin 4 → ℝ) (a : Ac d) : ∃ r : ℝ, ta hor (fun i => (y i : ℂ)) a = r := by
  cases a with
  | inl e => exact ⟨Real.exp (y 0 * dpl true e.1 + y 1 * dpl false e.1) * (1 + y 3 * FHG.skw hor e.1), by unfold ta; push_cast; rfl⟩
  | inr p => exact ⟨1, by simp [ta]⟩
lemma ta_zero (hor : Bool) (a : Ac d) : ta hor 0 a = 1 := by cases a <;> simp [ta]
theorem balgB (P : Params) (hor : Bool) : Balg (pmB d P hor J) where
  k0 := by show (Finset.filter (fun z : MkB d J => z.head = true) ∅).card = 0; simp
  kadd G G' h := by
    classical
    show (Finset.filter (fun z : MkB d J => z.head = true) (G ∪ G')).card = _
    rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]; rfl
  w0 ω := by show wT P hor J 0 ω.1 = 1; unfold wT; simp [ta_zero]
  wi0 Q ω := by show wiT Q.1 P hor J 0 ω.1 = 1; unfold wiT; simp [ta_zero]
  wreal Q ω y := by
    classical
    show (wiT Q.1 P hor J (fun i => (y i : ℂ)) ω.1).im = 0
    unfold wiT
    choose r hr using ta_real (d := d) hor y
    simp only [hr]
    rw [show (∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then ((r (ω.1.1.2.2 i) : ℝ) : ℂ) else 1) = ((∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then r (ω.1.1.2.2 i) else 1 : ℝ) : ℂ) by
      push_cast; exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_mul, Complex.ofReal_im]
  plain Q ω G h := by
    intro z hz _
    have hz' := (Finset.mem_filter.1 hz)
    rcases h z hz'.1 with h1 | h1
    · exact absurd (lt_trans (by norm_num) h1) hz'.2
    · exact h1

/-! ## splitting of the density -/
lemma vl_meas (ω : Hs d) (x : Pl d) : Measurable fun t : ℝ => ((vl ω x t).n : ℝ) := by
  classical
  let v : ℝ → (Fin ω.1.1 → Bool) := fun t i => decide (ω.2 i ≤ t)
  have hv : Measurable v := measurable_pi_lambda _ fun i => measurable_to_bool (by
    have : (fun t : ℝ => decide (ω.2 i ≤ t)) ⁻¹' {true} = Set.Ici (ω.2 i) := by ext t; simp
    rw [this]; exact measurableSet_Ici)
  have key : ∀ t t', v t = v t' → vl ω x t = vl ω x t' := fun t t' h => by
    have : ∀ i, (ω.2 i ≤ t ↔ ω.2 i ≤ t') := fun i => by simpa [v] using congrFun h i
    unfold vl; simp only [this]
  let F : (Fin ω.1.1 → Bool) → ℝ := fun s => if h : ∃ t, v t = s then ((vl ω x h.choose).n : ℝ) else 0
  have : (fun t : ℝ => ((vl ω x t).n : ℝ)) = F ∘ v := by
    funext t
    have h : ∃ t', v t' = v t := ⟨t, rfl⟩
    show _ = F (v t); simp only [F]; rw [dif_pos h, key _ _ h.choose_spec]
  rw [this]; exact (measurable_of_countable F).comp hv
lemma inT_meas (Q : Box) : MeasurableSet {t : ℝ | inT Q J t} := by
  have e : {t : ℝ | inT Q J t} = ⋃ k : ℤ, {t : ℝ | |t - (Q.t0 + Q.len / 2) - J * k| < Q.len / 2} := by
    ext t; simp only [Set.mem_setOf_eq, Set.mem_iUnion]; unfold inT
    exact ⟨fun h => ⟨round ((t - (Q.t0 + Q.len / 2)) / J), h⟩, fun ⟨k, h⟩ => (cdf_min dpos _ k).trans_lt h⟩
  rw [e]
  exact MeasurableSet.iUnion fun k => (isOpen_lt (by fun_prop) continuous_const).measurableSet
lemma vl_int (ω : Hs d) (x : Pl d) (S : ℝ → Prop) (hS : MeasurableSet {t | S t}) (a b : ℝ) : open Classical in IntervalIntegrable (fun t => if S t then ((vl ω x t).n : ℝ) else 0) volume a b := by
  classical
  refine (intervalIntegrable_const (c := (2:ℝ))).mono_fun ((Measurable.ite hS (vl_meas ω x) measurable_const).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
  show ‖(if S t then ((vl ω x t).n : ℝ) else 0)‖ ≤ ‖(2:ℝ)‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  split_ifs
  · have : ∀ a : Letter, |(a.n : ℝ)| ≤ 2 := fun a => by cases a <;> norm_num [Letter.n]
    exact (this _).trans (by norm_num)
  · simp
lemma ocR_split (ω : Hs d) (Q : Box) : ocR J ω (fun _ _ => True) = ocR J ω (fun x t => inS Q x ∧ inT Q J t) + ocR J ω (fun x t => ¬ (inS Q x ∧ inT Q J t)) := by
  classical
  unfold ocR; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have m : MeasurableSet {t : ℝ | inS Q x ∧ inT Q J t} := by
    by_cases h : inS Q x
    · simpa [h] using inT_meas (J := J) Q
    · simp [h]
  rw [← intervalIntegral.integral_add (vl_int ω x _ m _ _) (vl_int ω x (fun t => ¬ (inS Q x ∧ inT Q J t)) m.compl _ _)]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [if_true]
  by_cases h : inS Q x ∧ inT Q J t
  · rw [if_pos h, if_neg (not_not.2 h), add_zero]
  · rw [if_neg h, if_pos h, zero_add]
theorem splitB (P : Params) (hor : Bool) (Q) (y : C.Fld) (ω) : (pmB d P hor J).w y ω = (pmB d P hor J).wi Q y ω * (pmB d P hor J).wo Q y ω := by
  classical
  show wT P hor J y ω.1 = wiT Q.1 P hor J y ω.1 * woT Q.1 P hor J y ω.1
  unfold wT wiT woT
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Complex.exp_add, ocR_split ω.1 Q.1]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
  · congr 1; push_cast; ring
end geo
end FH.PB
#print axioms FH.PB.bgeoB
#print axioms FH.PB.balgB
#print axioms FH.PB.splitB
