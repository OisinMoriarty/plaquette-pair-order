/-
FH.R4_Struct: examples for `CoreRec` (Lemma D.17′), `CellRecOk` (Lemma D.11) and, CONDITIONAL on the pressure limit, the four prior assertions and the torus hypotheses, `Set10` (setting of D.10).
The records have flux 0 and the velocity is `v = 0`. No axioms, no `sorry`.
-/
import FH.R4_Fill
import FH.X_D17pp
import FH.DX_Torus
import FH.DR_Sat2
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R4
open FH FH.DR FH.X
variable {i n e : ℕ} {P : Params} {h : ℝ}

/-- a dyadic cube of the grid of level `e` is a cell -/
theorem sub_cel {k : Ix} (hk : k.Ok e) : subBox (QQ i n e) e k.a k.b k.c = cel i n k := by
  have X : ∀ a : ℕ, a ≤ 2 ^ e → xplane 0 false 0 (0 + (LL i n e : ℕ)) e a = a * hh i n := fun a ha => by
    have := Q_pl i n e a (j := 0) (k := 0) (Nat.zero_le _) (by simpa using ha)
    simp only [zero_add, pow_zero, mul_one, add_zero, Nat.cast_zero, mul_zero] at this
    rw [zero_add]; exact_mod_cast this
  obtain ⟨a, b, c⟩ := k; obtain ⟨h1, h2, h3⟩ := hk
  dsimp only at h1 h2 h3
  have w : ∀ a : ℕ, (((a + 1 : ℕ) : ℤ) * (hh i n : ℕ) - (a : ℤ) * (hh i n : ℕ)).toNat = hh i n := fun a => by
    have : (((a + 1 : ℕ) : ℤ) * (hh i n : ℕ) - (a : ℤ) * (hh i n : ℕ)) = (hh i n : ℕ) := by push_cast; ring
    rw [this, Int.toNat_natCast]
  have t : tplane (QQ i n e) e c = 1 / 2 + c * hh i n := by
    have := Q_tp i n e c 0 0 (Nat.zero_le _); simpa using this
  have s : ((LL i n e : ℕ) : ℝ) / 2 ^ e = hh i n := by rw [LL_eq]; push_cast; field_simp
  unfold subBox
  simp only [Fin.exBox] at t ⊢
  simp only [X a h1.le, X (a + 1) h1, X b h2.le, X (b + 1) h2, w, t, s]; rfl
def ts0' (e : ℕ) : Fin (2 ^ e) → ℝ := fun _ => 0
theorem lower_of_one_le {x : ℝ} {Z : ℝ≥0∞} (hx : x ≤ 0) (hZ : 1 ≤ Z) : lower x Z := by
  unfold lower logZ
  rw [if_neg (one_pos.trans_le hZ).ne']
  split_ifs with h
  · exact le_top
  · have : (1 : ℝ) ≤ Z.toReal := by have := ENNReal.toReal_mono h hZ; simpa using this
    exact_mod_cast hx.trans (Real.log_nonneg this)
/-- the record without actions -/
def r0 (i n e : ℕ) : Record := ⟨ww i n e, ww i n e, []⟩
theorem rc_r0 (ts : Fin (2 ^ e) → ℝ) {k : Ix} (hk : k.Ok e) : rc i n e (2 ^ e) ts k = r0 i n e := by
  unfold rc r0; rw [if_neg fun hc => by have := hk.2.1; omega]
open Classical in
/-- **`CoreRec` has an example**: `Qv` the cube of side `L`, `k = e`, the record with the palette word and no actions, `v = 0`, any `a`, `ω ≥ 0` -/
theorem coreRec_ex (hy : Hy i n e (2 ^ e) P P.h₀) (hC : 0 ≤ P.C₀) (he : 5 ≤ e) (a : ℝ) {ω : ℝ} (hω : 0 ≤ ω) : X.CoreRec P a ω 0 (QQ i n e) e he (r0 i n e) := by
  have s0 : 0 ≤ (QQ i n e).s := zero_le_one.trans QQ1
  have cl : (r0 i n e).clock = [] := rfl
  have mem : ∀ p ∈ coreTiles P (QQ i n e) e, ∃ k : Ix, k.Ok e ∧ p.1 = cel i n k ∧ p.2 ∈ allTiles (gB i) (cel i n k) := fun p hp => by
    unfold coreTiles at hp
    obtain ⟨q, hq, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hp
    have q1 := (Finset.mem_filter.1 hq).1
    simp only [Finset.mem_product, Finset.mem_range] at q1
    have hk : (⟨q.1, q.2.1, q.2.2.1⟩ : Ix).Ok e := ⟨q1.1, q1.2.1, q1.2.2.1⟩
    have E := sub_cel (i := i) (n := n) hk
    refine ⟨_, hk, E, ?_⟩
    have := (Finset.mem_filter.1 hT).1
    rw [hy.B] at this; rw [← E]; exact this
  have fl : ∀ p ∈ coreTiles P (QQ i n e) e, flux P p.1 (r0 i n e) p.2 = 0 := fun p hp => by
    obtain ⟨k, hk, e1, e2⟩ := mem p hp
    rw [e1]
    have on : onTile (cel i n k) (r0 i n e) p.2 = [] := rfl
    unfold flux
    cases hf : p.2.f <;> dsimp only <;> rw [on]
    all_goals first
      | (simp [sumDn]; done)
      | (have := (word_cel hy.i1 hk e2 (by rw [hf]; rfl)).1
         simp only [r0]; rw [this, hy.ν]; simp [sumDn])
  have gd : ∀ p ∈ coreTiles P (QQ i n e) e, ¬ Bad P P.h₀ p.1 (r0 i n e) p.2 := fun p hp => by
    obtain ⟨k, hk, e1, e2⟩ := mem p hp
    rw [e1, ← rc_r0 (ts0' e) hk]; exact good hy hk e2
  have kp : ∀ (Q : Box) T, KP Q (r0 i n e) T = 0 := fun _ _ => rfl
  refine ⟨fun a ha => by simp [r0] at ha, by simp [netCount, r0, sumDn], by simp [netParity, r0], ?_⟩
  exact {
    wf := fun a ha => by simp [r0] at ha
    t2 := by rw [Finset.sum_eq_zero fun p _ => kp _ _]; push_cast; positivity
    t3 := by rw [cl]; simp
    t4 := by rw [cl]; simp [gaps]; positivity
    t6a := fun p hp hb => absurd hb (gd p hp)
    t6b := by
      rw [Finset.sum_eq_zero fun p hp => absurd (Finset.mem_filter.1 hp).2 (gd p (Finset.mem_filter.1 hp).1)]; positivity
    t7 := by
      rw [Finset.sum_eq_zero fun p hp => by
        rw [kp]
        have : 0 ≤ P.C₀ * (QQ i n e).s ^ (2 * P.σ) * p.2.width p.1 ^ 2 := by positivity
        rw [max_eq_left (by push_cast; linarith), mul_zero]]
      positivity
    trace := by
      rw [Finset.sum_eq_zero fun p hp => by
        rw [fl p hp]
        have : p.2.f.dot (0 : V3_D) = 0 := by cases p.2.f <;> simp [Face.dot]
        rw [this]; simp [hfun]]
      positivity }

/-! ## `CellRecOk` -/
/-- the cell record: palette word, no cut events -/
def cr (i n e : ℕ) : CellRec := ⟨((0, 0), 1 / 2), ww i n e, 0, Fin.elim0⟩
theorem cut_eq (i n e : ℕ) : cutBox (LL i n e) (LL_pos i n e) (cr i n e).y = QQ i n e := rfl
theorem kerNo_ge {Φ : History → ℝ} (hΦ : ∀ h, 0 ≤ Φ h) (hμ : P.μ = 0) (Q : Box) (w : Word) : 1 ≤ kernelNo P Φ Q ⟨w, w, []⟩ (∅ : Set ℝ) := by
  unfold kernelNo
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum fun i => i.elim0)
  have hs : simplex Q 0 ∩ {ts | ∀ i, ts i ∉ (∅ : Set ℝ)} = Set.univ := by ext ts; simp [simplex, StrictMono]
  rw [hs, Measure.restrict_univ]
  have hv : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by simp [volume_pi]
  calc (1 : ℝ≥0∞) = ∫⁻ _ : Fin 0 → ℝ, 1 := by rw [lintegral_const, hv, mul_one]
    _ ≤ _ := lintegral_mono fun ts => ?_
  simp only [weight, allActs, chron, run, Record.timed]
  simp only [List.map_nil, List.ofFn_zero, List.append_nil]
  have : run (List.mergeSort ([] : List Timed) fun a b => decide (a.t ≤ b.t)) w = some w := by simp [run]
  simp [run, hμ]
  exact hΦ _
/-- **`CellRecOk` has an example**: no cut events, `v = 0`; state with zero potential, `μ = p = 0`, `ν = 1`; any `C_H, ε ≥ 0`, `a` -/
theorem cellRec_ex (hy : Hy i n e 0 P P.h₀) (hh0 : 0 ≤ P.h₀) (hC : 0 ≤ P.C₀) (hμ : P.μ = 0) (hp : P.p = 0) (Df Lam r₀ a : ℝ) {CH ε : ℝ} (h1 : 0 ≤ CH) (h2 : 0 ≤ ε) :
    CellRecOk ⟨P, fun _ _ => 0, Df, Lam, r₀⟩ CH a ε (LL i n e) (LL_pos i n e) 0 (cr i n e) := by
  have hd : ∀ t t', (cr i n e).data t t' = rec0 pal2 (LL_pos i n e) P.B := fun t t' => by rw [hy.B]; rfl
  have b1 : 512 ≤ P.B := by rw [hy.B]; unfold gB; have : 2 ^ 1 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hy.i1; omega
  have b2 : P.B ≤ LL i n e := by rw [hy.B]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have b3 : 256 ∣ LL i n e := ⟨2 ^ i * 2 ^ (n + e), by unfold LL gB; ring⟩
  have fl := fun T hT => rec0_flux pal2 (LL_pos i n e) (P := P) b3 b1 b2 hy.ν (T := T) (tile_ok (LL_pos i n e) hT)
  have gd := fun T hT => rec0_good pal2 (LL_pos i n e) (P := P) b3 b1 b2 hy.ν (T := T) (tile_ok (LL_pos i n e) hT) hh0
  have m0 : (0 : ℝ) ≤ LL i n e := Nat.cast_nonneg _
  have fb : (cr i n e).forbidden = ∅ := by ext t; simp only [CellRec.forbidden, cr, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; rintro ⟨i, -⟩; exact i.elim0
  exact {
    geo := fun i => i.elim0
    disj := fun i => i.elim0
    short := by
      have : ∑ j, Real.log (1 / ((cr i n e).ev j).len) = 0 := Finset.sum_of_isEmpty (ι := Fin 0) _
      rw [this]; positivity
    d9 := fun t _ t' _ => by
      have k := kerNo_ge (P := P) (Φ := PhiDel (fun _ _ => 0) (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y)) (fun h => by simp [PhiDel]) hμ (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y) (ww i n e)
      rw [fb]
      refine lower_of_one_le ?_ k
      show P.p * _ - _ ≤ 0
      rw [hp, zero_mul, zero_sub]; exact neg_nonpos.2 (by positivity)
    bounds := fun t _ t' _ => by
      rw [hd]
      exact {
        trace := by
          rw [Finset.sum_eq_zero fun T hT => by rw [cut_eq, fl T hT]; simp [hfun]]; positivity
        bigbad := fun T hT hb => absurd hb (gd T hT)
        badvol := by
          classical
          refine (le_of_eq (Finset.sum_eq_zero fun T hT => absurd (Finset.mem_filter.1 hT).2 (gd T (Finset.mem_filter.1 hT).1))).trans ?_
          positivity
        t7 := by
          refine (le_of_eq (Finset.sum_eq_zero fun T hT => ?_)).trans ?_
          · have k0 : KP (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y) (rec0 pal2 (LL_pos i n e) P.B) T = 0 := rfl
            have : 0 ≤ (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y).s := m0
            have : 0 ≤ P.C₀ * (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y).s ^ (2 * P.σ) * T.width (cutBox (LL i n e) (LL_pos i n e) (cr i n e).y) ^ 2 := by positivity
            rw [k0, max_eq_left (by push_cast; linarith), mul_zero]
          · positivity
        cnt := by simp only [rec0, List.length_nil]; push_cast; positivity
        plane := fun b hb => by simp [rec0] at hb
        gap := fun f => by simp [rec0, gaps]; positivity }
    sect := fun t _ t' _ f => by
      rw [hd, cut_eq]
      refine (fl _ (top_mem _ _ f)).trans ?_
      have : f.dot (0 : V3_D) = 0 := by cases f <;> simp [Face.dot]
      rw [this]; ring }

/-! ## `Set10`, conditional -/
/-- **`Set10` holds as soon as** the state is standard (`SOk`, which contains the existence of the pressure), the constants of 0.5 are in order, the four prior assertions hold at the sides
`[3D_f/2, (1-c_gap)D]` and the torus hypotheses `G14` at the tori. The prior range is not empty as soon as `3D_f/2 ≤ (1-c_gap)D`. -/
theorem set10_ex {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {S : State} {D κ a : ℝ} {m : ℕ} (hS : SOk P₀ c S)
    (h1 : 1 ≤ S.Df) (h2 : S.Df ^ 4 ≤ S.Lam) (h3 : Real.exp (2 * S.Lam ^ 2) ≤ S.r₀) (h4 : S.P.ε₀ = 0)
    (hA : ∀ s, 3 / 2 * S.Df ≤ s → s ≤ (1 - c.cgap) * D → A.F S s ∧ A.P S s ∧ A.F1 S s ∧ A.C11 S s) (hG : ∀ m' : ℕ, b₀ ∣ m' → 0 < m' → (m' : ℝ) ≤ (1 - c.cgap) * D → G14 S m')
    (hm : b₀ ∣ m) (m0 : 0 < m) (hD : (m : ℝ) ≤ (1 - c.cgap) * D) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (ha : a = (m : ℝ) ^ (-(γp S.P))) : Set10 A G14 P₀ c S D κ m a := by
  have p : 0 ≤ (m : ℝ) ^ (-(γp S.P)) := by positivity
  refine ⟨hS, ⟨hA, h1, h2, h3, by rw [h4]; positivity, by rw [h4]; simp⟩, hG, hm, m0, hD, ?_, ?_⟩
  · rw [ha]; exact mul_le_of_le_one_left p hκ1
  · rw [ha]; exact le_mul_of_one_le_left p ((one_le_inv₀ hκ).2 hκ1)
/-- with the concrete constants `exP` and level 5, for all large cubes -/
theorem core_cell_conc : ∀ᶠ n in Filter.atTop, (∀ a : ℝ, X.CoreRec (exP 1 0 one_pos) a 1 0 (QQ 5 n 5) 5 le_rfl (r0 5 n 5)) ∧
    ∀ a : ℝ, CellRecOk exS1 1 a 1 (LL 5 n 5) (LL_pos 5 n 5) 0 (cr 5 n 5) := by
  filter_upwards [hq_ex 5] with n hn
  exact ⟨fun a => coreRec_ex (hy_ex n (by norm_num) hn _) (by norm_num [exP]) le_rfl a zero_le_one,
    fun a => cellRec_ex (hy_ex n (by norm_num) hn _) (by norm_num [exP]) (by norm_num [exP]) rfl rfl 1 1 1 a zero_le_one zero_le_one⟩
#print axioms core_cell_conc
#print axioms coreRec_ex
#print axioms cellRec_ex
#print axioms set10_ex
end FH.R4
