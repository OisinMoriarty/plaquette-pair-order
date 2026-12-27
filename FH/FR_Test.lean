/-
FH.FR_Test: small consequences used to test the encodings of Part F (F_Defs, F_Stmt, F_Stmt2 against the working text.md), and two points of the
text (F.13, l. 3787; F.4, l. 3608). No axioms, no `sorry`.
-/
import FH.FR_Stmt2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable {rk : RankRule} {X : Fixd}

/-! ## 1. Extra tests with `r < r₀` -/
/-- The old assertion F says nothing at sides `s < K r₀`: no extra test has `r₀ ≤ r ≤ s/K`. So the old F.22 was empty for `D < K r₀`. -/
theorem AssertF_vacuous (P : Params) (Λ r₀ : ℝ) (Φ : MPot) {s : ℝ} (hs : s < P.K * r₀) : AssertF rk X P Λ r₀ Φ s := by
  intro Q H Hact b lam ext G Fl e _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _
  have : (P.K : ℝ) * r₀ ≤ P.K * e.r := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  linarith
/-! ## 2. F.11: the test functions of the old encoding do not vanish outside the candidate -/
/-- At every point on the outer side of the face, at any distance, over the inner part of the patch, the old `φ^{last}` equals `1`. So
`F11sum` counts every pin of the parent there. -/
theorem philast_outside (Q : Box) (T : Tile) {s : ℝ} (hs : 0 < s) (z : V3) (hz : inw T.f * (nrm T.f z - facePlane Q T.f) ≤ 0)
    (hp : 2 * s ≤ pdist Q T z) : philast Q T s z = 1 := by
  have h0 : depthz Q T z = 0 := by
    unfold depthz; apply max_eq_left
    split <;> linarith
  have h1 : 2 ≤ pdist Q T z / s := by rw [le_div_iff₀ hs]; exact hp
  unfold philast ramp
  have h2 : (1 : ℝ) ≤ max (pdist Q T z / s - 1) 0 := le_max_of_le_left (by linarith)
  rw [h0, zero_div, sub_zero, max_eq_right zero_le_one, min_eq_right h2, min_self]
/-- The new sum ignores such a pin. -/
theorem inner_outside (Q : Box) (T : Tile) (φ : V3 → ℝ) (z : V3) (hz : inw T.f * (nrm T.f z - facePlane Q T.f) < 0) :
    @ite _ (innerS Q T.f z) (Classical.propDecidable _) (φ z) 0 = 0 := by
  rw [if_neg]; exact not_le.2 hz
/-- items 1, 2 of F.11 for the corrected functions -/
theorem F11geomv_proved : F11geomv := by
  intro Q T v₀ z hv hd
  have r0 : ∀ x, 0 ≤ ramp x := fun x => le_min (le_max_right _ _) zero_le_one
  have r1 : ∀ x, ramp x ≤ 1 := fun x => min_le_right _ _
  have rm : ∀ x y, x ≤ y → ramp x ≤ ramp y := fun x y h => min_le_min_right _ (max_le_max_right _ (by linarith))
  have p0 : 0 ≤ pdist Q T z := Metric.infDist_nonneg
  constructor
  · intro v hvv hne
    have v0 : 0 < v := by linarith
    by_contra hc
    apply hne
    unfold phivI
    have h1 : 0 ≤ ramp (pdist Q T z / v) - ramp (pdist Q T z / (2 * v)) := by
      have := rm (pdist Q T z / (2 * v)) (pdist Q T z / v) (div_le_div_of_nonneg_left p0 v0 (by linarith)); linarith
    by_cases a : v ≤ pdist Q T z
    · by_cases b : pdist Q T z ≤ 4 * v
      · have c : v < depu Q T.f z := by by_contra h; exact hc ⟨a, b, not_lt.1 h⟩
        have : 1 - depu Q T.f z / v ≤ 0 := by have := (one_lt_div v0).2 c; linarith
        rw [max_eq_left this]; exact min_eq_right h1
      · have b' := (not_le.1 b).le
        have e1 : ramp (pdist Q T z / v) = 1 := by
          unfold ramp; apply min_eq_right; apply le_max_of_le_left
          have : 4 ≤ pdist Q T z / v := by rw [le_div_iff₀ v0]; exact b'
          linarith
        have e2 : ramp (pdist Q T z / (2 * v)) = 1 := by
          unfold ramp; apply min_eq_right; apply le_max_of_le_left
          have : 2 ≤ pdist Q T z / (2 * v) := by rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        rw [e1, e2, sub_self]; exact min_eq_left (le_max_left _ _)
    · have a' := (not_le.1 a).le
      have e1 : ramp (pdist Q T z / v) = 0 := by
        have := (div_le_one v0).2 a'
        unfold ramp; rw [max_eq_right (by linarith)]; simp
      have e2 : ramp (pdist Q T z / (2 * v)) = 0 := by
        have := (div_le_one (by positivity : 0 < 2 * v)).2 (by linarith : pdist Q T z ≤ 2 * v)
        unfold ramp; rw [max_eq_right (by linarith)]; simp
      rw [e1, e2, sub_self]; exact min_eq_left (le_max_left _ _)
  · intro i
    refine ⟨le_min (r0 _) (le_max_left _ _), ?_⟩
    have tel : ∀ i : ℕ, (∑ k ∈ Finset.range i, phivI Q T (v₀ * 2 ^ k) z) ≤ ramp (pdist Q T z / v₀) - ramp (pdist Q T z / (v₀ * 2 ^ i)) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [Finset.sum_range_succ]
        have : phivI Q T (v₀ * 2 ^ i) z ≤ ramp (pdist Q T z / (v₀ * 2 ^ i)) - ramp (pdist Q T z / (v₀ * 2 ^ (i + 1))) := by
          have e : v₀ * 2 ^ (i + 1) = 2 * (v₀ * 2 ^ i) := by ring
          rw [e]; exact min_le_left _ _
        linarith
    have := min_le_left (ramp (pdist Q T z / (v₀ * 2 ^ i))) (max 0 (1 - depu Q T.f z / (v₀ * 2 ^ i)))
    have h2 := tel i
    have h3 := r1 (pdist Q T z / v₀)
    unfold philastI; linarith

/-! ## 3. F.13, l. 3787: "Loose legs of actions in the lateral strip are dropped" -/
/-- the graph with the leg `e` deleted (its label set to zero) -/
def Graph.drop (G : Graph) (e : Fin G.E) : Graph := { G with edge := fun i => if i = e then { G.edge e with ne := 0, pe := 0 } else G.edge i }
/-- If (B2) holds at the head `v` of `e` and the leg `e` carries count or parity, then (B2) fails at `v` once the leg is dropped and the action and the
other edges are kept. So a leg may be dropped only together with all edges of its node. (The case of the tail is the same with the sign changed.) -/
theorem drop_breaks_B2 (G : Graph) (e : Fin G.E) (h : LocalRule G (G.edge e).hd) (hl : (G.edge e).tl ≠ (G.edge e).hd)
    (hn : (G.edge e).ne ≠ 0 ∨ (G.edge e).pe ≠ 0) : ¬ LocalRule (G.drop e) (G.edge e).hd := by
  classical
  intro h'
  set v := (G.edge e).hd with hv
  have key : ∀ (M : Type) (_ : AddCommGroup M) (lab lab' : Fin G.E → M), (∀ i, i ≠ e → lab' i = lab i) →
      ∑ i, lab i = ∑ i, lab' i + (lab e - lab' e) := by
    intro M _ lab lab' hh
    rw [← Finset.add_sum_erase _ lab (Finset.mem_univ e), ← Finset.add_sum_erase _ lab' (Finset.mem_univ e),
      Finset.sum_congr rfl fun i hi => (hh i (Finset.ne_of_mem_erase hi))]
    abel
  obtain ⟨a1, a2⟩ := h
  obtain ⟨b1, b2⟩ := h'
  have hd' : ∀ i, ((G.drop e).edge i).hd = (G.edge i).hd := by
    intro i; show (if i = e then _ else _ : GEdge G.N).hd = _
    split
    · rename_i hi; rw [hi]
    · rfl
  have tl' : ∀ i, ((G.drop e).edge i).tl = (G.edge i).tl := by
    intro i; show (if i = e then _ else _ : GEdge G.N).tl = _
    split
    · rename_i hi; rw [hi]
    · rfl
  have ne' : ∀ i, i ≠ e → ((G.drop e).edge i).ne = (G.edge i).ne := fun i hi => by simp [Graph.drop, hi]
  have pe' : ∀ i, i ≠ e → ((G.drop e).edge i).pe = (G.edge i).pe := fun i hi => by simp [Graph.drop, hi]
  have nee : ((G.drop e).edge e).ne = 0 := by simp [Graph.drop]
  have pee : ((G.drop e).edge e).pe = 0 := by simp [Graph.drop]
  have k1 := key ℤ inferInstance (fun i => if (G.edge i).hd = v then (G.edge i).ne else 0) (fun i => if ((G.drop e).edge i).hd = v then ((G.drop e).edge i).ne else 0)
    fun i hi => by simp only [hd', ne' i hi]
  have k2 := key ℤ inferInstance (fun i => if (G.edge i).tl = v then (G.edge i).ne else 0) (fun i => if ((G.drop e).edge i).tl = v then ((G.drop e).edge i).ne else 0)
    fun i hi => by simp only [tl', ne' i hi]
  have k3 := key (ZMod 2) inferInstance (fun i => (if (G.edge i).hd = v then (G.edge i).pe else 0) + (if (G.edge i).tl = v then (G.edge i).pe else 0))
    (fun i => (if ((G.drop e).edge i).hd = v then ((G.drop e).edge i).pe else 0) + (if ((G.drop e).edge i).tl = v then ((G.drop e).edge i).pe else 0))
    fun i hi => by simp only [hd', tl', pe' i hi]
  simp only [hd', tl', nee, ite_self, sub_zero, if_neg hl, ← hv, if_true] at k1 k2
  simp only [hd', tl', pee, ite_self, sub_zero, if_neg hl, ← hv, if_true, add_zero] at k3
  have b1' : (∑ x, if (G.edge x).hd = v then ((G.drop e).edge x).ne else 0) - (∑ x, if (G.edge x).tl = v then ((G.drop e).edge x).ne else 0) =
      (G.node v).dn - (G.node v).src := by
    refine Eq.trans ?_ b1
    congr 1 <;> refine Finset.sum_congr rfl fun i _ => ?_
    · rw [hd']
    · rw [tl']
  have b2' : ∑ x, ((if (G.edge x).hd = v then ((G.drop e).edge x).pe else 0) + if (G.edge x).tl = v then ((G.drop e).edge x).pe else 0) =
      (G.node v).dpar := by
    refine Eq.trans ?_ b2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hd', tl']
  rcases hn with hn | hn
  · apply hn
    have a1' := a1
    rw [k1, k2] at a1'; linarith
  · apply hn; rw [k3, b2'] at a2; simpa using a2

/-! ## 4. F.4, l. 3608: the cells of the partition are cubes of B.D1 -/
/-- the dyadic cube of side `256·2^k` with index `i`, relative to a corner `o` of the rounding lattice and a real starting time `τ` -/
def dyBox (ph : Phase) (τ : ℝ) (k : ℕ) (i : ℤ × ℤ × ℤ) : Box where
  x1 := ph.o.1 + i.1 * (b₀ * 2 ^ k : ℕ)
  x2 := ph.o.2 + i.2.1 * (b₀ * 2 ^ k : ℕ)
  L1 := b₀ * 2 ^ k
  L2 := b₀ * 2 ^ k
  t0 := τ + i.2.2 * (b₀ * 2 ^ k : ℕ)
  len := (b₀ * 2 ^ k : ℕ)
  s := (b₀ * 2 ^ k : ℕ)
  ph := ph
  hlen := by simp only [b₀]; positivity
/-- They are exact cubes of B.D1: `L_s = s`, on the rounding lattice, time length exactly `s`. So P applies as stated, and no box that is not
a cube is needed: a dyadic cube is kept when its double does not meet the cutting planes; what is left lies within `O(1)` of them and goes to (F8). -/
theorem dyBox_cube (ph τ k i) : (dyBox ph τ k i).IsCube := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, rfl, ?_, rfl⟩
  · simp only [dyBox, add_sub_cancel_left]; push_cast; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
  · simp only [dyBox, add_sub_cancel_left]; push_cast; exact Dvd.dvd.mul_left (Dvd.intro _ rfl) _
  · exact Dvd.intro _ rfl
  · exact Dvd.intro _ rfl
  · simp only [dyBox, sub_self, abs_zero]; positivity
/-- Whitney choice at one point: at distance `≥ 2·256` from the cutting set `F` there is a level `k` whose cube through the point has side `w` with
`2w ≤ dist < 4w`; so it does not meet `F` and lies within `4w` of it, as l. 3608 says. -/
theorem whitney_level {ρ : ℝ} (h : 2 * 256 ≤ ρ) : ∃ k : ℕ, 2 * ((b₀ * 2 ^ k : ℕ) : ℝ) ≤ ρ ∧ ρ < 4 * ((b₀ * 2 ^ k : ℕ) : ℝ) := by
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (x := ρ / 512) (y := (2 : ℝ)) (by rw [le_div_iff₀ (by norm_num)]; linarith) one_lt_two
  refine ⟨k, ?_, ?_⟩ <;> push_cast [b₀]
  · rw [le_div_iff₀ (by norm_num)] at h1; linarith
  · rw [div_lt_iff₀ (by norm_num), pow_succ] at h2; linarith

/-! ## 5. F.13: the old count `n` is not controlled by the number of full edges -/
/-- `m` stations on the first layer of the face `x₁ = 0`, each with one loose edge of label zero through the lateral face -/
def combG (m : ℕ) : Graph where
  N := 2 * m
  node := fun v => if v.1 < m then .station (0, 0) (v.1 + 1) else .station (-1, 0) ((v.1 - m : ℕ) + 1)
  E := m
  edge := fun e => ⟨⟨m + e.1, by omega⟩, ⟨e.1, by omega⟩, 0, 0, ((-1, 0), (e.1 : ℝ) + 1), ((0, 0), (e.1 : ℝ) + 1), true, 0⟩
def combQ (m : ℕ) : Box := ⟨0, 0, 256, 256, 0, m + 1, m + 1, ⟨(0, 0), false, false, false⟩, by positivity⟩
set_option maxRecDepth 20000 in
theorem comb_mem (m : ℕ) (i : ℤ) : ((i, 0) : Site) ∈ (combQ m).sites ↔ 0 ≤ i ∧ i < 256 := by
  unfold Box.sites combQ
  rw [Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
  push_cast; constructor
  · rintro ⟨⟨a, b⟩, _⟩; exact ⟨a, by linarith⟩
  · rintro ⟨a, b⟩; exact ⟨⟨a, by linarith⟩, by norm_num, by norm_num⟩
set_option maxRecDepth 20000 in
theorem comb_m0 (m : ℕ) (j : ℤ) : (Node.station (0, 0) j).site ∈ (combQ m).sites := by
  have h : ((0, 0) : Site) ∈ (combQ m).sites := by rw [comb_mem]; norm_num
  simpa only [Node.site] using h
set_option maxRecDepth 20000 in
theorem comb_m1 (m : ℕ) (j : ℤ) : (Node.station (-1, 0) j).site ∉ (combQ m).sites := by
  have h : ((-1, 0) : Site) ∉ (combQ m).sites := by rw [comb_mem]; norm_num
  simpa only [Node.site] using h
set_option maxRecDepth 20000 in
theorem combIn (m : ℕ) (e : Fin m) : ((combG m).node ((combG m).edge e).hd).In (combQ m) ∧ ¬ ((combG m).node ((combG m).edge e).tl).In (combQ m) := by
  constructor
  · have : (combG m).node ((combG m).edge e).hd = .station (0, 0) (e.1 + 1) := by simp [combG]
    rw [this]
    refine ⟨comb_m0 _ _, ?_, ?_⟩ <;> simp only [Node.time, combQ, Box.t1] <;> push_cast
    · positivity
    · have : (e.1 : ℝ) < m := by exact_mod_cast e.2
      linarith
  · have : (combG m).node ((combG m).edge e).tl = .station (-1, 0) (e.1 + 1) := by simp [combG]
    rw [this]; exact fun h => comb_m1 _ _ h.1
theorem combOk (m : ℕ) : GraphOk (combQ m) (combG m) := by
  have hst : ∀ v, ∃ x j, (combG m).node v = .station x j := by
    intro v; by_cases h : v.1 < m
    · exact ⟨(0, 0), v.1 + 1, by simp [combG, h]⟩
    · exact ⟨(-1, 0), ((v.1 - m : ℕ) : ℤ) + 1, by simp only [combG, h, if_false]⟩
  constructor
  · intro e; right; left; rfl
  · intro e; left; exact ⟨by simp [combG, adjacent], rfl, e.1 + 1, by simp [combG]⟩
  · intro e
    refine ⟨by simp [combG, Node.site], by simp [combG, Node.site], ?_, ?_⟩ <;> simp [combG, Node.time, η] <;> norm_num
  · intro v x u a a' s b h; obtain ⟨y, j, hh⟩ := hst v; rw [hh] at h; cases h
  · intro v h; obtain ⟨y, j, hh⟩ := hst v; rw [hh] at h; cases h
  · intro v x u a a' s j h; obtain ⟨y, j', hh⟩ := hst v; rw [hh] at h; cases h
  · intro v v' _ h; obtain ⟨y, j, hh⟩ := hst v; rw [hh] at h; cases h
  · intro v _; obtain ⟨y, j, hh⟩ := hst v
    constructor
    · rw [hh]; simp [combG, Node.dn, Node.src]
    · rw [hh]; simp [combG, Node.dpar]
set_option maxRecDepth 20000 in
/-- No full edge, but `m` edges in the count of `F_Stmt2.nNode`; the corrected count is zero. So `∑ n ≤ Ck` (l. 3803) fails for the old count. -/
theorem nNode_unbounded (m : ℕ) : GraphOk (combQ m) (combG m) ∧ nFull (combQ m) (combG m) = 0 ∧ m ≤ nNode (combQ m) (combG m) ∧ nIn (combQ m) (combG m) = 0 := by
  classical
  refine ⟨combOk m, ?_, ?_, ?_⟩
  · unfold nFull; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro e _ h; exact (combIn m e).2 h.1
  · unfold nNode
    refine le_trans ?_ (Nat.le_add_left _ _)
    rw [show (Finset.univ.filter fun e => ((combG m).node ((combG m).edge e).tl).In (combQ m) ∨ ((combG m).node ((combG m).edge e).hd).In (combQ m)) = Finset.univ
      from Finset.filter_true_of_mem fun e _ => Or.inr (combIn m e).1]
    simp [combG]
  · unfold nIn
    rw [Nat.add_eq_zero_iff]
    constructor <;> rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    · intro v _ h
      have := h.2.1
      by_cases hv : v.1 < m <;> simp [combG, hv, Node.isPhys] at this
    · intro e _ h
      have : (combG m).node ((combG m).edge e).tl = .station (-1, 0) (e.1 + 1) := by simp [combG]
      have h2 := h.2.1
      rw [this] at h2; exact comb_m1 _ _ h2

/-! ## 6. F.21 at `H = ∞` -/
/-- If every placement of a flag has a nonzero net count, the flag holds with probability one at `H = ∞`: one pin at its centre is enough. -/
theorem prob_top_of_net (rk : RankRule) (P : Params) (F : Flag) (h : MHist) (hn : ∀ Q', netCount Q' (candRec rk h Q') ≠ 0 ∨ ¬ Admitted P ⊤ Q' (candRec rk h Q')) :
    F.prob rk P ⊤ h = 1 := by
  have h0 : F.padm rk P ⊤ h = 0 := by
    have : ∀ Q', (@ite ℝ≥0∞ (Admitted P ⊤ Q' (candRec rk h Q')) (Classical.propDecidable _) 1 0) = 0 := fun Q' => by
      rw [if_neg]; intro ha; rcases hn Q' with h1 | h1
      · exact h1 (ha.2.2.1.2.2.2 rfl)
      · exact h1 ha
    unfold Flag.padm Flag.avg placeE
    simp only [this, lintegral_zero, mul_zero, ite_self, tsum_zero]
  unfold Flag.prob
  simp only [h0]
  cases F.mode <;> simp

/-! ## 7. F.5(i) without `H_act|m|` -/
theorem presG_empty (Q : Box) (lam : Record) (h : lam.caps = []) : presG Q lam Graph.empty = lam.timed := by
  classical
  have : lam.acts.filter (fun a => a.kind ≠ .cap) = lam.acts := by
    apply List.filter_eq_self.2; intro a ha
    by_contra hc
    have hk : a.kind = .cap := by simpa using hc
    have : a ∈ lam.caps := by unfold Record.caps; simp [ha, hk]
    rw [h] at this; cases this
  unfold presG; rw [this]; simp [Record.timed, Graph.empty]
/-- `E_ν M ≥ |m|` for an admitted witness without edges -/
theorem E_M_ge (c : Case) (w : Wit) {Cb : ℝ} (hok : w.Ok rk c Cb) (ha : w.adm = true) (hG : w.G = Graph.empty) (hf : w.mass rk c (fun _ => 1) ≠ ⊤) :
    ((w.m.natAbs : ℕ) : ℝ≥0∞) ≤ w.E rk c fun fl => ((w.h fl).M : ℝ≥0∞) := by
  have hw := hok.wall
  rw [ha, if_pos rfl] at hw
  have hcaps : w.wall.caps = [] := by
    have := hw.2; rw [hG] at this
    have e : capsOf rk w.Q Graph.empty = [] := rfl
    rw [e] at this; exact List.perm_nil.1 this
  have h0 : w.mass rk c (fun _ => 1) ≠ 0 := by
    intro h; have := hok.big; rw [h, logZ, if_pos rfl, EReal.bot_add] at this
    exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
  have key : ((w.m.natAbs : ℕ) : ℝ≥0∞) * w.mass rk c (fun _ => 1) ≤ w.mass rk c fun fl => ((w.h fl).M : ℝ≥0∞) := by
    unfold Wit.mass Zw ZG
    rw [mul_left_comm]; refine mul_le_mul_left' ?_ _
    rw [mul_left_comm]; refine mul_le_mul_left' ?_ _
    unfold kernelF
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun ev => ?_
    rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
    refine lintegral_mono fun ts => ?_
    simp only [mul_one]
    rw [hG, presG_empty _ _ hcaps]
    by_cases hz : weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext Graph.empty.marks) w.Q w.wall.wlo w.wall.whi w.wall.timed ts ev = 0
    · simp [hz]
    have hp := pins_ge c.P c.g w.b _ (fun a ha => (hw.1.1 a ha).1) ts ev hz
    have hM : ((w.m.natAbs : ℕ) : ℝ≥0∞) ≤ ((w.h ⟨k, ts, ev⟩).M : ℝ≥0∞) := by
      have : pinsOf ev ≤ (w.h ⟨k, ts, ev⟩).M := Nat.le_add_right _ _
      exact_mod_cast hp.trans this
    calc _ = weight c.P c.g w.b (PhiOnM c.Φ w.Q w.ext Graph.empty.marks) w.Q w.wall.wlo w.wall.whi w.wall.timed ts ev *
          ((w.Fl.map fun F => F.prob rk c.P c.H ⟨w.Q, w.wall, Graph.empty, ⟨k, ts, ev⟩, false⟩).prod * (w.ev ⟨k, ts, ev⟩ * ((w.m.natAbs : ℕ) : ℝ≥0∞))) := by ring
      _ ≤ _ := by gcongr
  unfold Wit.E
  rwa [ENNReal.le_div_iff_mul_le (.inl h0) (.inl hf)]
/-- The old F.5(i) forces `H_*|m| ≤ C D^δ (B₊ + |b|²D³ + D^{2+σ})` for all admitted walls with `λ_D → 0`, `B` being the loss *after* the compulsory
factor. No statement of the text gives this (D.20 bounds the loss from above only). -/
theorem F5i_forces (h5 : F_5i rk X) (Cb CA : ℝ) : ∃ C > 0, ∀ cρ c w gg, WSq rk X Cb CA cρ 0 c w gg → (∀ n, gg n = 0) →
    (∀ n, (w n).adm = true ∧ (w n).G = Graph.empty ∧ (w n).mass rk (c n) (fun _ => 1) ≠ ⊤) → ∀ᶠ n in atTop,
    er (c n).Hs * (((w n).m.natAbs : ℕ) : ℝ≥0∞) ≤ er (C * (c n).D ^ (c n).P.δ * (max (w n).B 0 + n3 (w n).b ^ 2 * (c n).D ^ 3 + (c n).D ^ (2 + (c n).P.σ))) := by
  obtain ⟨C, hC, h⟩ := h5 Cb CA
  refine ⟨C, hC, fun cρ c w gg hw hg hh => ?_⟩
  filter_upwards [(h cρ 0 c w gg hw hg fun n => .inr rfl).1] with n hn
  have h2 := E_M_ge (c n) (w n) (hw.ok n) (hh n).1 (hh n).2.1 (hh n).2.2
  refine (mul_le_mul_left' h2 _).trans (hn.trans (le_of_eq ?_))
  unfold Wit.A; rw [hg n, add_zero]

/-! ## 8. Old statements that imply the corrected ones -/
theorem abs_Fpart_le (P : Params) (h : MHist) (Q' : Box) (v : ℝ) (big : Bool) (L : List (Set V3)) (gs : Set V3 → Fin 3 → ℝ) :
    |Fpart P h Q' v big L gs| ≤ FpartAbs P h Q' v big L gs := by
  unfold Fpart FpartAbs
  induction L with
  | nil => simp
  | cons S L ih =>
    simp only [List.map_cons, List.sum_cons]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    split <;> simp
theorem F_4_to_v (h : F_4 rk X) : F_4v rk X := by
  intro q Nm hq
  obtain ⟨C₃, h3, C₄, h4, h⟩ := h q 1 Nm hq one_pos
  exact ⟨C₃, h3, C₄, h4, fun P Df Λ r₀ Φ D w₀ w₁ R H Hact rs β => h P Df Λ r₀ Φ D w₀ w₁ R H Hact rs β⟩
/-- `A` with the smaller additional term of the old encoding -/
theorem WSqv.toOld {Df0 Cb CA cρ : ℝ} {ℓ : ℝ≥0∞} {md : Mode} {c : ℕ → Case} {w : ℕ → Wit} {gg : ℕ → ℝ} (h : WSqv rk X Df0 Cb CA cρ ℓ md c w gg) :
    ∃ g0 : ℕ → ℝ, WSq rk X Cb CA cρ ℓ c w g0 ∧ ∀ n, (w n).A (c n) (g0 n) ≤ (w n).A (c n) (gg n) := by
  have hg := h.gauge
  cases md with
  | free => exact ⟨gg, ⟨h.sq.old, h.rng, h.ok, h.lim, .inl fun n => ⟨(hg n).2, .inl (hg n).1⟩, h.small⟩, fun _ => le_rfl⟩
  | zero =>
    have hA : ∀ n, (w n).A (c n) 0 ≤ (w n).A (c n) (gg n) := fun n => by
      unfold Wit.A; rw [(hg.2 n).2.2]; have : 0 ≤ (Hm (c n).Hact (w n).m).toReal := ENNReal.toReal_nonneg
      linarith
    exact ⟨fun _ => 0, ⟨h.sq.old, h.rng, h.ok, h.lim, .inr (.inl ⟨fun n => ⟨rfl, (hg.2 n).1⟩, hg.1⟩), fun n => (hA n).trans (h.small n)⟩, hA⟩
  | pos => exact ⟨gg, ⟨h.sq.old, h.rng, h.ok, h.lim, .inr (.inr ⟨hg.2, hg.1⟩), h.small⟩, fun _ => le_rfl⟩
  | top => exact ⟨gg, ⟨h.sq.old, h.rng, h.ok, h.lim, .inl fun n => ⟨(hg n).2.2, .inr (hg n).2.1⟩, h.small⟩, fun _ => le_rfl⟩
/-- the old F.7 is stronger than the text: it implies the corrected one -/
theorem F_7_to_v (h : F_7 rk X) : F_7v rk X := by
  intro Cb CA
  obtain ⟨C, hC, h⟩ := h Cb CA
  refine ⟨C, hC, 0, fun cρ ℓ md c w gg hc hw => ?_⟩
  obtain ⟨g0, h0, hA⟩ := hw.toOld
  filter_upwards [h cρ ℓ c w g0 hc h0, h0.sq.top.eventually_gt_atTop 0] with n hn hD
  exact hn.trans (mul_le_mul_of_nonneg_left (hA n) (by positivity))

#print axioms F11geomv_proved
#print axioms drop_breaks_B2
#print axioms dyBox_cube
#print axioms nNode_unbounded
#print axioms prob_top_of_net
#print axioms F5i_forces
#print axioms F_7_to_v
end FH
