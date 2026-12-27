/-
FH.KQ_Low: **the lower bound `c_per |z|² ≤ q_j(z)`** (Lemma D.16(i), v27 l. 3392) from (GP) (l. 3087-3091, lower half of (G28) in Theorem G.14) and the change of prefix (Theorem C.11(d), (C21), l. 3093).
The torus of side `d_j` is opened at one plane per direction (`FH.HX.Cu.KQ.tor_open`, Lemma B.7(2)). In the text `a₀ = (d_j/R)^γ` "converges when `d` is rounded"; here (GP) is used at a fixed `a₀` slightly below the limit, and the
convexity of `log sup Z` along the ray through `z` (`sup_cvx`) does the rest; this needs `q_j(0) ≤ 0`. No axioms, no `sorry`.
-/
import FH.KQ_Mono
import FH.HX_WZT
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH FH.T.U FH.HX.Cu
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {P₀ : Params} {c : DConst}
/-- **(GP)**, l. 3087-3091, at `a = a₀ d^{-γ}`, for a sequence of states and tori with the hypotheses `G14` of Theorem G.14. `Ψ S d` is the unpinned prefix `Φ^{[J(d)]}` of the state. The clause for `γ'` is not used here -/
def GPlow (P₀ : Params) (c : DConst) (G14 : State → ℕ → Prop) (Ψ : State → ℕ → MPot) (cper : ℝ) : Prop :=
  ∀ (S : ℕ → State) (m : ℕ → ℕ), (∀ n, StateOk P₀ c (S n)) → (∀ n, b₀ ∣ m n ∧ 0 < m n) → (∀ n, G14 (S n) (m n)) → Tendsto m atTop atTop → ∀ a₀ > 0, ∀ (z : V3_D), ∀ ε > 0, ∀ᶠ n in atTop,
    er (Real.exp (((S n).P.p + (a₀ * (m n : ℝ) ^ (-P₀.γ)) ^ 2 * (cper * V3_D.sq z - ε)) * (m n : ℝ) ^ 3)) ≤ FHG.Zper (S n).P 0 (FHG.Fld.of ((a₀ * (m n : ℝ) ^ (-P₀.γ)) • z)) (Ψ (S n) (m n)) (m n) (m n)
/-- **Theorem C.11(d) with (C21)**, l. 3093: the prefix at the side `m` of a torus and the potential of the state (read without markers) differ by a potential of incidence `B`, `m³B ≤ C`; both obey (A1) -/
def Pfx (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (Ψ : State → ℕ → MPot) : Prop :=
  ∃ (C : ℝ) (m₀ : ℕ), ∀ S D, StateOk P₀ c S → Ok S D → ∀ m : ℕ, m₀ ≤ m → b₀ ∣ m → (m : ℝ) ≤ (1 - c.cgap) * D → FHGR.U.PotOkM S.P.ε₀ (Ψ S m) ∧ ∃ B, (m : ℝ) ^ 3 * B ≤ C ∧
    ∃ β : Finset Cell → ℝ, (∀ X h, |Ψ S m X h [] - S.Φ X h| ≤ β X) ∧ ∀ (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B
/-- the potential read without markers is admissible too; the kernels of this file read no marker -/
def strip (Φ : MPot) : MPot := fun X h _ => Φ X h []
theorem strip_ok {e : ℝ} {Φ : MPot} (h : FHGR.U.PotOkM e Φ) : FHGR.U.PotOkM e (strip Φ) where
  reads := fun X x x' _ _ a _ => by
    refine h.reads X x x' [] [] a ?_
    rw [List.filter_nil]
  norm := by obtain ⟨β, b1, b2⟩ := h.norm; exact ⟨β, fun X x _ => b1 X x [], b2⟩
  small := h.small
  periods := fun a j X x _ e1 e2 => h.periods a j X x [] e1 e2
  rev := fun X x _ r => h.rev X x [] r
  refl := fun ax X x _ => h.refl ax X x []
  nopin := fun X x _ r => h.nopin X x [] r
  meas := fun X w _ n us => h.meas X w [] n us
  empty := fun x _ => h.empty x []
  conn := fun X r x _ => h.conn X r x []
theorem strip_sup {S : State} {Φ : MPot} (h : Sup S Φ) : Sup S (strip Φ) := ⟨h.1, strip_ok h.2⟩
theorem strip_per (P : Params) (g : ℝ) (y : FHG.Fld) (Φ : MPot) (d J : ℕ) : FHG.Zper P g y (strip Φ) d J = FHG.Zper P g y Φ d J := by
  have e : ∀ w base, FHG.PhiT (strip Φ) d J w base [] = FHG.PhiT Φ d J w base [] := fun w base => by
    have l : FHG.liftM d J [] = [] := by unfold FHG.liftM; simp
    unfold FHG.PhiT; simp only [l]; rfl
  have m : FHG.Graph.empty.marks = [] := rfl
  unfold FHG.Zper FHG.ZT FHG.weightT
  simp only [m, e]
/-- opening one torus -/
theorem tor_low {S : State} (hP : PotOk S.P S.Φ) {Φ Ψ : MPot} (h : Sup S Φ) (h' : FHGR.U.PotOkM S.P.ε₀ Ψ) {B : ℝ}
    (hB : ∃ β : Finset Cell → ℝ, (∀ X h, |Ψ X h [] - S.Φ X h| ≤ β X) ∧ ∀ (z : Cell) (T : Finset (Finset Cell)), (∀ X ∈ T, z ∈ X) → ∑ X ∈ T, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B)
    {str : ℝ} (h0 : 0 ≤ str) {M : ℕ} (hM : 1 ≤ M) {b : V3_D} (hb : n3 b ≤ 1) {x G : ℝ} (hx : openSup S str (cubeBox M) b ≤ (x : EReal))
    (hG : er (Real.exp G) ≤ FHG.Zper S.P 0 (FHG.Fld.of b) Ψ (b₀ * M) (b₀ * M)) : G ≤ (56 + 4224 * S.P.τ) * ((b₀ : ℝ) * M) ^ 2 + ((b₀ : ℝ) * M) ^ 3 * B + x := by
  letI : FHGR.U.Item3 := ⟨fun _ => False, fun _ h => h.elim⟩
  rw [← strip_per] at hG
  replace hB : IncL (strip Ψ) (strip Φ) B := by
    obtain ⟨β, b1, b2⟩ := hB
    exact ⟨β, fun X x _ => by have := b1 X x; rw [h.1] at this; exact this, b2⟩
  replace h' := strip_ok h'
  replace h := strip_sup h
  have b2 : 2 ≤ b₀ := by norm_num [b₀]
  have d2 : 2 ≤ b₀ * M := le_trans b2 (Nat.le_mul_of_pos_right _ hM)
  set d := b₀ * M with hd
  have dr : ((d : ℕ) : ℝ) = (b₀ : ℝ) * M := by rw [hd]; push_cast; ring
  have tr : openSup S str (FHG.tbox d d) b ≤ (x : EReal) := by
    refine openSup_tr hP (a := (0, 0)) (j := 0) (by simp) (by simp) (Q' := cubeBox M) ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩ str b hx
    · show b₀ * max M 1 = d; rw [max_eq_left hM]
    · show b₀ * max M 1 = d; rw [max_eq_left hM]
    · show (0 : ℝ) = 0 + ((0 : ℤ) : ℝ); simp
    · rw [cb_len hM]; simp only [FHG.tbox]; rw [if_pos (by omega), dr]
  have t := FH.HX.Cu.KQ.tor_open d2 (C := Unrestricted str (FHG.tbox d d)) (fun w L hL => FH.HX.Cu.KQ.recT_str h0 d2 w hL) (P := S.P) le_rfl zero_le_one hb h'
  have s : FH.HX.Cu.KQ.SC S.P 0 b (strip Ψ) (FHG.tbox d d) (Unrestricted str (FHG.tbox d d)) ≤ er (Real.exp (((b₀ : ℝ) * M) ^ 3 * B)) * er (Real.exp x) := by
    refine iSup₂_le fun lam hl => ?_
    refine (Zo_tail S.P 0 b (Φ' := strip Φ) (a := ((b₀ : ℝ) * M) ^ 3 * B) (fun y => ?_) lam).trans (mul_le_mul_left' ?_ _)
    · have := (abs_le.1 (IncL.tb h' h.2 hB (d := d) (by omega) y)).2
      rw [dr] at this; linarith
    · rw [← zfree_zo h]
      exact FH.K.up_iff.1 ((le_iSup₂ (f := fun lam (_ : Unrestricted str (FHG.tbox d d) lam) => logZ (Zfree S b .open_ (FHG.tbox d d) lam)) lam hl).trans tr)
  have f := hG.trans (t.trans (mul_le_mul_left' s _))
  rw [er_exp, er_exp, dr] at f
  have := Real.exp_le_exp.1 ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 f)
  linarith
/-- the ratio `λ_n = ρ (2^j b₀ M_j/R)^{-γ}` -/
theorem ratio_ev {γ ρ : ℝ} (g0 : 0 < γ) (r0 : 0 < ρ) (r1 : ρ < 1) (j : ℕ) : ∀ᶠ D : ℝ in atTop,
    ρ * D ^ (-γ) ≤ ρ * (2 ^ j : ℝ) ^ (-γ) * ((b₀ : ℝ) * dIdx D j) ^ (-γ) ∧ ρ * (2 ^ j : ℝ) ^ (-γ) * ((b₀ : ℝ) * dIdx D j) ^ (-γ) ≤ D ^ (-γ) := by
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have pj : (0 : ℝ) < 2 ^ j := by positivity
  -- (1-t)^{-γ} ≤ 1/ρ for small t
  have cont : Tendsto (fun D : ℝ => ρ * (1 - b₀ * 2 ^ j / D) ^ (-γ)) atTop (𝓝 (ρ * 1)) := by
    refine Tendsto.const_mul _ ?_
    have t : Tendsto (fun D : ℝ => 1 - b₀ * 2 ^ j / D) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := (b₀ : ℝ) * 2 ^ j)).div_atTop (tendsto_id (α := ℝ))
      simpa using this.const_sub 1
    have := t.rpow_const (p := -γ) (Or.inl one_ne_zero)
    simpa using this
  rw [mul_one] at cont
  filter_upwards [cont.eventually (gt_mem_nhds r1), eventually_gt_atTop (2 * (b₀ * 2 ^ j) : ℝ), eventually_gt_atTop 0] with D h1 h2 D0
  have f1 : D / 2 ^ j / b₀ < (dIdx D j : ℝ) + 1 := Nat.lt_floor_add_one _
  have f2 : (dIdx D j : ℝ) ≤ D / 2 ^ j / b₀ := Nat.floor_le (by positivity)
  rw [div_lt_iff₀ b0] at f1; rw [le_div_iff₀ b0] at f2
  rw [div_lt_iff₀ pj] at f1; rw [le_div_iff₀ pj] at f2
  set s := (b₀ : ℝ) * dIdx D j with hs
  have s0 : 0 < s := by nlinarith
  have e : ρ * (2 ^ j : ℝ) ^ (-γ) * s ^ (-γ) = ρ * (s * 2 ^ j) ^ (-γ) := by rw [Real.mul_rpow s0.le pj.le]; ring
  rw [e]
  have up : s * 2 ^ j ≤ D := by linarith
  have lo : D * (1 - b₀ * 2 ^ j / D) ≤ s * 2 ^ j := by
    rw [mul_sub, mul_one, mul_div_cancel₀ _ D0.ne']; linarith
  have q0 : 0 < 1 - b₀ * 2 ^ j / D := by
    rw [sub_pos, div_lt_one D0]; nlinarith [mul_pos b0 pj]
  refine ⟨mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) up (by linarith)) r0.le, ?_⟩
  calc _ ≤ ρ * (D * (1 - b₀ * 2 ^ j / D)) ^ (-γ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) lo (by linarith)) r0.le
    _ = D ^ (-γ) * (ρ * (1 - b₀ * 2 ^ j / D) ^ (-γ)) := by rw [Real.mul_rpow D0.le q0.le]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) h1.le
set_option maxHeartbeats 1000000 in
theorem low_j {Ok : State → ℝ → Prop} {G14 : State → ℕ → Prop} {Ψ : State → ℕ → MPot} {cper : ℝ} (hc : 0 ≤ cper) (h0 : 0 ≤ c.str)
    (pot : ∀ S D, StateOk P₀ c S → Ok S D → ∃ Φ, Sup S Φ) (meas : ∀ S D, Ok S D → DR.MeasOk S.Φ) (g14 : ∀ S D, StateOk P₀ c S → Ok S D → Tori G14 c S D)
    (gp : GPlow P₀ c G14 Ψ cper) (pfx : Pfx P₀ c Ok Ψ) (R : Run A P₀ c) (hOk : ∀ n, Ok (R.S n) (R.D n)) {j : ℕ} (hj : 1 ≤ j) {z : V3_D} {v v₀ : ℝ} (hv : QjLim R j z v) (hv0 : QjLim R j 0 v₀) (v0 : v₀ ≤ 0) :
    cper * V3_D.sq z ≤ v := by
  have E := (R.ok 0).exp
  have g1 : P₀.γ < 1 / 2 := by rw [← (R.ok 0).same.γ]; exact E.γhalf
  have g0 : 0 < P₀.γ := by rw [← (R.ok 0).same.γ]; exact E.θpos.trans E.θγ
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have t0 := P₀.hτ
  have sq0 : 0 ≤ V3_D.sq z := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨C, m₀, pfx⟩ := pfx
  have gap := (R.ok 0).d1.gap
  -- for each ρ < 1 and ε
  have key : ∀ ρ, 0 < ρ → ρ < 1 → ∀ ε > 0, ρ * (cper * V3_D.sq z) ≤ v + 3 * ε / ρ := by
    intro ρ r0 r1 ε hε
    have mj : Tendsto (fun n => b₀ * max (dIdx (R.D n) j) 1) atTop atTop := by
      have t1 : Tendsto (fun n => dIdx (R.D n) j) atTop atTop := by
        unfold dIdx
        exact tendsto_nat_floor_atTop.comp ((R.top.atTop_div_const (by positivity)).atTop_div_const b0)
      refine tendsto_atTop_mono (fun n => ?_) t1
      exact (le_max_left _ 1).trans (Nat.le_mul_of_pos_left _ (by norm_num [b₀]))
    -- tori exist only for large R; replace the first members of the run
    have side := R.top.eventually (side_ev (K := 56 + 4224 * P₀.τ + |C|) (e := ε) g1 hε j z g0)
    obtain ⟨N, hN⟩ := eventually_atTop.1 side
    set f : ℕ → ℕ := fun n => max n N
    have ff : Tendsto f atTop atTop := tendsto_atTop_mono (fun n => le_max_left n N) tendsto_id
    have mle : ∀ n, ((b₀ * dIdx (R.D (f n)) j : ℕ) : ℝ) ≤ (1 - c.cgap) * R.D (f n) := fun n => by
      have D1 := R.one (f n)
      have f2 : (dIdx (R.D (f n)) j : ℝ) ≤ R.D (f n) / 2 ^ j / b₀ := Nat.floor_le (by positivity)
      rw [le_div_iff₀ b0] at f2
      have p2 : (2 : ℝ) ≤ 2 ^ j := by simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hj
      have : R.D (f n) / 2 ^ j ≤ R.D (f n) / 2 := div_le_div_of_nonneg_left (by linarith) (by norm_num) p2
      push_cast; nlinarith [gap.2]
    have ev := gp (fun n => R.S (f n)) (fun n => b₀ * dIdx (R.D (f n)) j) (fun n => R.ok _) (fun n => ⟨Dvd.intro _ rfl, Nat.mul_pos (by norm_num [b₀]) (hN _ (le_max_right n N)).2.1⟩)
      (fun n => g14 _ _ (R.ok _) (hOk _) _ (Dvd.intro _ rfl) (Nat.mul_pos (by norm_num [b₀]) (hN _ (le_max_right n N)).2.1) (mle n))
      ((mj.comp ff).congr fun n => by simp only [Function.comp]; rw [max_eq_left (hN _ (le_max_right n N)).2.1]) (ρ * (2 ^ j : ℝ) ^ (-P₀.γ)) (by positivity) z ε hε
    have l1 := ff.eventually (hv ε hε)
    have l2 := ff.eventually (hv0 ε hε)
    have l3 := ff.eventually (R.top.eventually (ratio_ev g0 r0 r1 j))
    have l4 := (mj.comp ff).eventually (eventually_ge_atTop m₀)
    obtain ⟨n, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := (((ev.and l1).and l2).and l3).and l4 |>.exists
    have e6 := hN (f n) (le_max_right n N)
    have mlen := mle n
    set k := f n
    obtain ⟨D1, M1, -, s1, s2⟩ := e6
    have hS := R.ok k
    have hγ := hS.same.γ
    have hτ := hS.same.τ
    dsimp only at e1 e2 e3
    have ha : aR (R.S k).P (R.D k) = (R.D k) ^ (-P₀.γ) := by unfold aR; rw [hγ]
    rw [ha] at e2 e3
    simp only [Function.comp] at e5
    rw [max_eq_left M1] at e5
    set D := R.D k
    set M := dIdx D j
    set a := D ^ (-P₀.γ)
    have a0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
    have mc : ((b₀ * M : ℕ) : ℝ) = (b₀ : ℝ) * M := by push_cast; ring
    rw [mc] at e1 mlen
    set W := (b₀ : ℝ) * M
    have W0 : 1 ≤ W := by
      have : (1 : ℝ) ≤ M := by exact_mod_cast M1
      have : (1 : ℝ) ≤ b₀ := by norm_num [b₀]
      nlinarith
    set a' := ρ * (2 ^ j : ℝ) ^ (-P₀.γ) * W ^ (-P₀.γ)
    set l := a' / a with hl
    have la : a' = l * a := by rw [hl]; field_simp
    have lr : ρ ≤ l := by rw [hl, le_div_iff₀ a0]; exact e4.1
    have l1 : l ≤ 1 := by rw [hl, div_le_one a0]; exact e4.2
    have l0 : 0 < l := lt_of_lt_of_le r0 lr
    have q2 := e2.2; have q3 := e3.2
    change openSup _ _ (cubeBox M) _ ≤ _ at q2
    change openSup _ _ (cubeBox M) _ ≤ _ at q3
    rw [show (Qj D j).vol = W ^ 3 from cb_vol M1] at q2 q3
    have cv := FH.K.sup_cvx hS.pot (meas _ _ (hOk k)) l0.le (show 0 ≤ 1 - l by linarith) (by ring) q2 q3
    rw [show l • a • z + (1 - l) • a • (0 : V3_D) = a' • z by rw [smul_zero, smul_zero, add_zero, smul_smul, ← la]] at cv
    obtain ⟨pp, B, hB, hI⟩ := pfx _ _ hS (hOk k) (b₀ * M) e5 (Dvd.intro _ rfl) (by rw [mc]; exact mlen)
    rw [mc] at hB
    have nb : n3 (a' • z) ≤ 1 := by
      rw [n3_smul (by positivity)]
      have : n3 (a • z) ≤ 1 := s2
      rw [n3_smul a0.le] at this
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) this
      exact e4.2
    obtain ⟨Φ, hΦ⟩ := pot _ _ hS (hOk k)
    have T := tor_low hS.pot hΦ pp hI h0 M1 nb cv (by exact e1)
    rw [hτ] at T
    have c1 : C ≤ |C| * W ^ 2 := (le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ W0))
    have pW : 0 < a ^ 2 * W ^ 3 := by positivity
    have s1' : (56 + 4224 * P₀.τ) * W ^ 2 + |C| * W ^ 2 ≤ ε * (a ^ 2 * W ^ 3) := by have := s1; linarith
    have fin : a ^ 2 * W ^ 3 * (l ^ 2 * (cper * V3_D.sq z - ε)) ≤ a ^ 2 * W ^ 3 * (ε + l * (v + ε) + (1 - l) * (v₀ + ε)) := by
      rw [la] at T
      change _ ≤ _ + W ^ 3 * B + _ at T
      nlinarith
    have fin2 := le_of_mul_le_mul_left fin pW
    have w1 : (1 - l) * v₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) v0
    have w2 : l ^ 2 * ε ≤ ε := mul_le_of_le_one_left hε.le (pow_le_one₀ l0.le l1)
    set X := cper * V3_D.sq z
    have X0 : 0 ≤ X := mul_nonneg hc sq0
    have w3 : l * (l * X) ≤ l * (v + 3 * ε / l) := by
      rw [mul_add, mul_div_cancel₀ _ l0.ne']; nlinarith
    have w4 := le_of_mul_le_mul_left w3 l0
    have w5 : 3 * ε / l ≤ 3 * ε / ρ := div_le_div_of_nonneg_left (by linarith) r0 lr
    have w6 := mul_le_mul_of_nonneg_right lr X0
    linarith
  have k2 : ∀ ρ, 0 < ρ → ρ < 1 → ρ * (cper * V3_D.sq z) ≤ v := fun ρ r0 r1 => le_of_forall_pos_le_add fun ε hε => by
    have := key ρ r0 r1 (ε * ρ / 3) (by positivity)
    rwa [show 3 * (ε * ρ / 3) / ρ = ε by field_simp] at this
  have t : Tendsto (fun ρ : ℝ => ρ * (cper * V3_D.sq z)) (𝓝[<] 1) (𝓝 (1 * (cper * V3_D.sq z))) := (tendsto_id.mul_const _).mono_left nhdsWithin_le_nhds
  rw [one_mul] at t
  refine le_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ h
  exact k2 ρ h.1 h.2
end FH.KQ
#print axioms FH.KQ.low_j
