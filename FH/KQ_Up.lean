/-
FH.KQ_Up: **the upper bound `q_j(z) ≤ max(C₁, C_bare) |z|²`** (Lemma D.16(i) with the paragraph "Which upper constant", v27 l. 3394-3400), from P at the prior sides ((F4) without graph and flags, `H = ∞`) and (F8).
The cube of side `d_j` is divided into cubes of side `s ∈ [b₀R^θ, 4b₀R^θ]`, `2γ/(1-σ) < θ < γ/(γ+δ)`, and slabs. Difference to the text: `s` does not depend on `z` (so `z = 0` is included), and the slabs have total thickness at most `b₀ d_j/s`,
not `O(s)`, so the crude bound B.8 is enough for them and Lemma F.4 is not needed; for `s < 3D_f/2` the bound `ε₀ D_f ≤ 1` is enough. No axioms, no `sorry`.
-/
import FH.KQ_Mono
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.KQ
open FH FH.T.U
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {P₀ : Params} {c : DConst}
/-- **(F4) for the unmarked open kernel**, `H = ∞`, no graph, no flags, unrestricted wall: what the predicate `A.P` of S-prior has to give -/
def P4 (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (C₁ C₂ : ℝ) : Prop := ∀ S D, StateOk P₀ c S → Ok S D → ∀ s, 1 ≤ s → A.P S s →
  ∀ (Q : Box) (lam : Record) (b : Fin 3 → ℝ), Q.IsCube → Q.s = s → FHG.Unrestr Q lam → n3 b ≤ min (s ^ (-S.P.γ)) (s ^ (-S.P.δ) * s ^ (-S.P.γ)) →
    Zfree S b .open_ Q lam ≤ er (Real.exp (S.P.p * Q.vol + C₁ * n3 b ^ 2 * Q.vol + C₂ * s ^ (2 + S.P.σ)))
/-- **(F8)**, l. 3617, for cubes, `H = ∞`, no graph (`k = 0`): `C_bare` is the constant of `|b|²` -/
def F8c (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) (Cb : ℝ) : Prop := ∃ C : ℝ, ∀ S D, StateOk P₀ c S → Ok S D → ∀ (Q : Box) (lam : Record) (b : Fin 3 → ℝ), Q.IsCube → 1 ≤ Q.s → Q.s ≤ D →
  FHG.Unrestr Q lam → n3 b ≤ 1 → Zfree S b .open_ Q lam ≤ er (Real.exp (S.P.p * Q.vol + Cb * n3 b ^ 2 * Q.vol + C * (S.P.ε₀ * Q.vol + Q.s ^ 2)))
/-- the kernel does not read the kind of an action, and a strip of width at most 16 is the strip of "unrestricted wall" -/
theorem unr_half {S : State} {str : ℝ} (h16 : str ≤ 16) {Q : Box} {b : V3_D} {x : ℝ} (H : ∀ lam, FHG.Unrestr Q lam → Zfree S b .open_ Q lam ≤ er (Real.exp x)) : openSup S str Q b ≤ (x : EReal) := by
  unfold openSup
  refine iSup₂_le fun lam hl => FH.K.up_iff.2 ?_
  have e : Zfree S b .open_ Q lam = Zfree S b .open_ Q ⟨lam.wlo, lam.whi, lam.acts.map fun a => { a with kind := .half }⟩ := by
    unfold Zfree Zcirc
    have : (⟨lam.wlo, lam.whi, lam.acts.map fun a => { a with kind := .half }⟩ : Record).timed = lam.timed := by
      unfold Record.timed; rw [List.map_map]; rfl
    rw [this]
  rw [e]
  refine H _ fun a ha => ?_
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
  obtain ⟨h1, h2, h3, f, h4⟩ := hl y hy
  exact ⟨rfl, h1, h2, h3, f, h4.trans h16⟩
/-- the exponent of the small cubes and the numbers for large `R` -/
theorem num_ev {γ σ δ : ℝ} (g0 : 0 < γ) (s0 : 0 < σ) (d0 : δ = σ / 8) (s1 : 50 * σ < 1 - 2 * γ) : ∃ θ : ℝ, 0 < θ ∧ ∀ (j : ℕ) (x K ε : ℝ), 0 ≤ x → 0 < ε → ∀ᶠ D : ℝ in atTop,
    1 ≤ D ^ θ ∧ 4 * (b₀ : ℝ) * D ^ θ ≤ D / 4 ∧ 2 * D ^ θ ≤ (dIdx D j : ℝ) ∧ D ^ (-γ) * x ≤ (4 * (b₀ : ℝ) * D ^ θ) ^ (-(γ + δ)) ∧ K * (D ^ θ) ^ (σ - 1) ≤ ε * (D ^ (-γ)) ^ 2 := by
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have p1 : 0 < 1 - σ := by linarith
  have p2 : 0 < γ + δ := by rw [d0]; linarith
  have lt : 2 * γ / (1 - σ) < γ / (γ + δ) := by
    rw [div_lt_div_iff₀ p1 p2, d0]; nlinarith
  obtain ⟨θ, h1, h2⟩ := exists_between lt
  have t0 : 0 < θ := lt_trans (by positivity) h1
  rw [div_lt_iff₀ p1] at h1
  rw [lt_div_iff₀ p2] at h2
  have t1 : θ < 1 := by by_contra h; push_neg at h; nlinarith
  refine ⟨θ, t0, fun j x K ε hx hε => ?_⟩
  have L1 := (tendsto_rpow_atTop (show 0 < 1 - θ by linarith)).eventually_ge_atTop (max (16 * b₀) (2 ^ (j + 2) * b₀) : ℝ)
  have L2 := (tendsto_rpow_atTop (show 0 < γ - θ * (γ + δ) by linarith)).eventually_ge_atTop (x * (4 * b₀) ^ (γ + δ))
  have L3 := (tendsto_rpow_atTop (show 0 < θ * (1 - σ) - 2 * γ by linarith)).eventually_ge_atTop (|K| / ε)
  filter_upwards [L1, L2, L3, eventually_ge_atTop (1 : ℝ)] with D l1 l2 l3 d1
  have D0 : 0 < D := by linarith
  have y0 : 0 < D ^ θ := Real.rpow_pos_of_pos D0 _
  have y1 : 1 ≤ D ^ θ := Real.one_le_rpow d1 t0.le
  have e1 : D ^ (1 - θ) * D ^ θ = D := by rw [← Real.rpow_add D0]; simp
  have m1 := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans l1) y0.le
  have m2 := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans l1) y0.le
  rw [e1] at m1 m2
  refine ⟨y1, by linarith, ?_, ?_, ?_⟩
  · have f1 : D / 2 ^ j / b₀ < (dIdx D j : ℝ) + 1 := Nat.lt_floor_add_one _
    have pj : (0 : ℝ) < 2 ^ j := by positivity
    have : 4 * D ^ θ ≤ D / 2 ^ j / b₀ := by
      rw [le_div_iff₀ b0, le_div_iff₀ pj]; rw [pow_add] at m2; linarith
    linarith
  · rw [Real.rpow_neg D0.le, Real.rpow_neg (show 0 ≤ 4 * (b₀ : ℝ) * D ^ θ by positivity), Real.mul_rpow (by positivity) y0.le, ← Real.rpow_mul D0.le, ← div_eq_inv_mul, div_le_iff₀ (Real.rpow_pos_of_pos D0 _), inv_mul_eq_div, le_div_iff₀ (by positivity), ← mul_assoc]
    calc _ ≤ D ^ (γ - θ * (γ + δ)) * D ^ (θ * (γ + δ)) := mul_le_mul_of_nonneg_right l2 (by positivity)
      _ = _ := by rw [← Real.rpow_add D0]; congr 1; ring
  · rw [div_le_iff₀ hε] at l3
    have e2 : (D ^ θ) ^ (σ - 1) = D ^ (-(θ * (1 - σ))) := by rw [← Real.rpow_mul D0.le]; congr 1; ring
    have e3 : (D ^ (-γ)) ^ 2 = D ^ (θ * (1 - σ) - 2 * γ) * D ^ (-(θ * (1 - σ))) := by
      rw [← Real.rpow_add D0, ← Real.rpow_natCast, ← Real.rpow_mul D0.le]; congr 1; push_cast; ring
    rw [e2, e3, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (by positivity)
set_option maxHeartbeats 4000000 in
theorem up_j {Ok : State → ℝ → Prop} {C₁ C₂ Cb : ℝ} (h0 : 0 ≤ c.str) (h16 : c.str ≤ 16) (hpot : ∀ S D, StateOk P₀ c S → Ok S D → ∃ Φ, Sup S Φ) (hP : P4 A P₀ c Ok C₁ C₂) (h8 : F8c P₀ c Ok Cb)
    (R : Run A P₀ c) (hOk : ∀ n, Ok (R.S n) (R.D n)) {j : ℕ} {z : V3_D} {v : ℝ} (hv : QjLim R j z v) : v ≤ max C₁ Cb * V3_D.sq z := by
  obtain ⟨C, h8⟩ := h8
  have E := (R.ok 0).exp
  have E1 : P₀.γ = (R.S 0).P.γ := (R.ok 0).same.γ.symm
  have E2 : P₀.σ = (R.S 0).P.σ := (R.ok 0).same.σ.symm
  have g0 : 0 < P₀.γ := by rw [E1]; exact E.θpos.trans E.θγ
  have s0 : 0 < P₀.σ := by rw [E2]; exact E.σpos
  have s1 : 50 * P₀.σ < 1 - 2 * P₀.γ := by rw [E1, E2]; exact E.s1
  have b0 : (0 : ℝ) < b₀ := by norm_num [b₀]
  have b1 : (1 : ℝ) ≤ b₀ := by norm_num [b₀]
  have τ0 := P₀.hτ
  have sq0 : 0 ≤ V3_D.sq z := Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨θ, θ0, num⟩ := num_ev (δ := P₀.δ) g0 s0 rfl s1
  set Cq := max C₁ Cb with hCq
  set C3 := |C₂| + 5 / 2 * |C| with hC3
  have C30 : 0 ≤ C3 := by positivity
  have kb : 0 ≤ Kb P₀.τ c.cμ := by unfold Kb; positivity
  set E' := (16 + 2112 * P₀.τ) * 6 + (Kb P₀.τ c.cμ + c.Mp + (|Cq| * V3_D.sq z + C3)) * (3 * (b₀ : ℝ)) with hE'
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨n, ⟨k1, k2⟩, k3⟩ := ((hv (ε / 2) (by linarith)).and (R.top.eventually (num j (n3 z) (C3 + E') (ε / 2) (Real.sqrt_nonneg _) (by linarith)))).and
    (R.top.eventually (side_ev (K := 0) (e := 1) (by linarith) one_pos j z g0)) |>.exists
  have hS := R.ok n
  have pri := R.prior n
  obtain ⟨Φ, hΦ⟩ := hpot _ _ hS (hOk n)
  have hγ := hS.same.γ
  have hσ := hS.same.σ
  have hδ : (R.S n).P.δ = P₀.δ := by unfold Params.δ; rw [hσ]
  have hτ := hS.same.τ
  obtain ⟨d1, M1, -, -, nb⟩ := k3
  obtain ⟨y1, y2, y3, y4, y5⟩ := k2
  have lo := k1.1
  have ha : aR (R.S n).P (R.D n) = (R.D n) ^ (-P₀.γ) := by unfold aR; rw [hγ]
  rw [ha] at lo
  set D := R.D n
  set M := dIdx D j
  set a := D ^ (-P₀.γ) with haa
  set y := D ^ θ
  have a0 : 0 < a := Real.rpow_pos_of_pos (by linarith) _
  have a1 : a ≤ 1 := by rw [haa, Real.rpow_neg (by linarith)]; exact inv_le_one_of_one_le₀ (Real.one_le_rpow d1 g0.le)
  have a2 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le a1
  change _ ≤ openSup _ _ (cubeBox M) _ at lo
  rw [show (Qj D j).vol = ((b₀ : ℝ) * M) ^ 3 from cb_vol M1] at lo
  -- the division `M = k w + r`
  set w₀ := ⌈y⌉₊ with hw₀
  have w1 : y ≤ w₀ := Nat.le_ceil _
  have w2 : (w₀ : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have w3 : 1 ≤ w₀ := by exact_mod_cast (y1.trans w1 : (1 : ℝ) ≤ w₀)
  have w4 : w₀ ≤ M := by exact_mod_cast (by linarith : (w₀ : ℝ) ≤ M)
  set k := M / w₀ with hk
  have k0 : 1 ≤ k := (Nat.one_le_div_iff w3).2 w4
  set w := M / k with hw
  set r := M % k with hr
  have hM : M = k * w + r := (Nat.div_add_mod M k).symm
  have r1 : r < k := Nat.mod_lt _ k0
  have w5 : w₀ ≤ w := by rw [hw, Nat.le_div_iff_mul_le k0, mul_comm]; exact Nat.div_mul_le_self _ _
  have w6 : w ≤ 2 * w₀ := by
    have : M < (k + 1) * w₀ := by rw [mul_comm]; exact Nat.lt_mul_div_succ M w3
    have h2 : k * w ≤ M := Nat.mul_div_le M k
    have h3 : k * w < k * (2 * w₀) := lt_of_le_of_lt h2 (this.trans_le (by nlinarith))
    exact (lt_of_mul_lt_mul_left h3 (Nat.zero_le _)).le
  have ww : 1 ≤ w := w3.trans w5
  have w5' : (w₀ : ℝ) ≤ w := by exact_mod_cast w5
  have w6' : (w : ℝ) ≤ 2 * w₀ := by exact_mod_cast w6
  set s := (b₀ : ℝ) * w with hs
  have sy : y ≤ s := by nlinarith
  have s4 : s ≤ 4 * b₀ * y := by rw [hs]; nlinarith
  have s1' : 1 ≤ s := y1.trans sy
  have spos : 0 < s := by linarith
  have sD : s ≤ D / 4 := s4.trans y2
  set η := y ^ (P₀.σ - 1) with hη
  have η0 : 0 < η := Real.rpow_pos_of_pos (by linarith) _
  have η1 : η ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos y1 (by linarith)
  have sη : s ^ (P₀.σ - 1) ≤ η := Real.rpow_le_rpow_of_nonpos (by linarith) sy (by linarith)
  have sσ : s ^ (2 + P₀.σ) = s ^ (P₀.σ - 1) * s ^ 3 := by rw [← Real.rpow_natCast s 3, ← Real.rpow_add spos]; congr 1; push_cast; ring
  have s2 : s ^ 2 ≤ s ^ (P₀.σ - 1) * s ^ 3 := by
    rw [← sσ, ← Real.rpow_natCast s 2]; exact Real.rpow_le_rpow_of_exponent_le s1' (by push_cast; linarith)
  have nz : n3 (a • z) ^ 2 = a ^ 2 * V3_D.sq z := by rw [n3_smul a0.le, mul_pow, n3_sq]
  have fld : n3 (a • z) ≤ min (s ^ (-(R.S n).P.γ)) (s ^ (-(R.S n).P.δ) * s ^ (-(R.S n).P.γ)) := by
    rw [hγ, hδ, n3_smul a0.le]
    have δ0 : 0 < P₀.δ := by unfold Params.δ; linarith
    have h1 : a * n3 z ≤ s ^ (-(P₀.γ + P₀.δ)) := y4.trans (Real.rpow_le_rpow_of_nonpos spos s4 (by linarith))
    refine le_min (h1.trans (Real.rpow_le_rpow_of_exponent_le s1' (by linarith))) (h1.trans (le_of_eq ?_))
    rw [← Real.rpow_add spos]; congr 1; ring
  -- one cube
  set AA := Cq * (a ^ 2 * V3_D.sq z) + C3 * η with hAA
  have one : ∀ B, GCube w B → openSup (R.S n) c.str B (a • z) ≤ (((R.S n).P.p * s ^ 3 + AA * s ^ 3 : ℝ) : EReal) := fun B hB => by
    refine unr_half h16 fun lam hl => ?_
    have bv := gc_vol hB
    have m0 : 0 ≤ a ^ 2 * V3_D.sq z * s ^ 3 := by positivity
    have mη : C3 * (s ^ (P₀.σ - 1) * s ^ 3) ≤ C3 * η * s ^ 3 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right sη (by positivity)) C30
    have e0 := hS.eps
    rcases lt_or_ge s (3 / 2 * (R.S n).Df) with hs1 | hs1
    · refine (h8 _ _ hS (hOk n) B lam (a • z) hB.1 (by rw [hB.2.1]; exact s1') (by rw [hB.2.1]; linarith) hl nb).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [bv, hB.2.1, nz]
      have q1 : (R.S n).P.ε₀ * s ^ 3 ≤ 3 / 2 * s ^ 2 := by
        have : (R.S n).P.ε₀ * s ≤ 3 / 2 := by have := pri.e1; nlinarith
        calc _ = ((R.S n).P.ε₀ * s) * s ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have q2 : C * ((R.S n).P.ε₀ * s ^ 3 + s ^ 2) ≤ 5 / 2 * |C| * (s ^ (P₀.σ - 1) * s ^ 3) := by
        refine (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans ?_
        have := mul_le_mul_of_nonneg_left (show (R.S n).P.ε₀ * s ^ 3 + s ^ 2 ≤ 5 / 2 * (s ^ (P₀.σ - 1) * s ^ 3) by linarith) (abs_nonneg C)
        linarith
      have q3 : Cb * (a ^ 2 * V3_D.sq z * s ^ 3) ≤ Cq * (a ^ 2 * V3_D.sq z * s ^ 3) := mul_le_mul_of_nonneg_right (le_max_right _ _) m0
      have q4 : 0 ≤ |C₂| * (s ^ (P₀.σ - 1) * s ^ 3) := by positivity
      have q5 : C3 * (s ^ (P₀.σ - 1) * s ^ 3) = |C₂| * (s ^ (P₀.σ - 1) * s ^ 3) + 5 / 2 * |C| * (s ^ (P₀.σ - 1) * s ^ 3) := by rw [hC3]; ring
      rw [hAA]; change _ + Cb * _ * s ^ 3 + C * ((R.S n).P.ε₀ * s ^ 3 + s ^ 2) ≤ _
      linarith
    · have ap := (pri.sides s hs1 (by have := mul_le_mul_of_nonneg_right hS.d1.gap.2 (show 0 ≤ D by linarith); linarith)).2.1
      refine (hP _ _ hS (hOk n) s s1' ap B lam (a • z) hB.1 hB.2.1 hl fld).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
      rw [bv, nz, hσ, sσ]
      have q2 : C₂ * (s ^ (P₀.σ - 1) * s ^ 3) ≤ |C₂| * (s ^ (P₀.σ - 1) * s ^ 3) := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      have q3 : C₁ * (a ^ 2 * V3_D.sq z * s ^ 3) ≤ Cq * (a ^ 2 * V3_D.sq z * s ^ 3) := mul_le_mul_of_nonneg_right (le_max_left _ _) m0
      have q4 : 0 ≤ 5 / 2 * |C| * (s ^ (P₀.σ - 1) * s ^ 3) := by positivity
      have q5 : C3 * (s ^ (P₀.σ - 1) * s ^ 3) = |C₂| * (s ^ (P₀.σ - 1) * s ^ 3) + 5 / 2 * |C| * (s ^ (P₀.σ - 1) * s ^ 3) := by rw [hC3]; ring
      rw [hAA]; change _ + C₁ * _ * s ^ 3 + _ ≤ _
      linarith
  have key := cube_div hΦ hS.mu (st_nu hS) (b := a • z) nb h0 hM k0 ww (p := (R.S n).P.p) (A := AA) one
  have fin := EReal.coe_le_coe_iff.1 (lo.trans key)
  rw [hτ] at fin
  set N : ℝ := (b₀ : ℝ) * M with hN
  have N0 : 0 < N := by have : (0 : ℝ) < M := by exact_mod_cast M1
                        positivity
  have k0' : (1 : ℝ) ≤ k := by exact_mod_cast k0
  have r1' : (r : ℝ) ≤ k := by exact_mod_cast r1.le
  have r0' : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have cA : |AA| ≤ |Cq| * V3_D.sq z + C3 := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ a ^ 2 * V3_D.sq z by positivity)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left sq0 a2) (abs_nonneg _)
    · rw [abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right C30 η1
  have e1 : (Kb P₀.τ c.cμ + |(R.S n).P.p| + |AA|) * (3 * ((b₀ : ℝ) * r)) ≤ (Kb P₀.τ c.cμ + c.Mp + (|Cq| * V3_D.sq z + C3)) * (3 * (b₀ : ℝ)) * k := by
    have h1 := hS.pr
    have h2 : (b₀ : ℝ) * r ≤ b₀ * k := mul_le_mul_of_nonneg_left r1' b0.le
    have h3 : 0 ≤ Kb P₀.τ c.cμ + |(R.S n).P.p| + |AA| := by positivity
    calc _ ≤ (Kb P₀.τ c.cμ + c.Mp + (|Cq| * V3_D.sq z + C3)) * (3 * ((b₀ : ℝ) * k)) := mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      _ = _ := by ring
  have e2 : (16 + 2112 * P₀.τ) * (3 * ((k : ℝ) + 1)) ≤ (16 + 2112 * P₀.τ) * 6 * k := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have E0 : 0 ≤ E' := by
    have h1 := (abs_nonneg _).trans hS.pr
    rw [hE']; positivity
  have ks : (k : ℝ) * s ≤ N := by
    have : (k : ℝ) * w ≤ M := by exact_mod_cast (by omega : k * w ≤ M)
    rw [hs, hN]; nlinarith
  have kN : (k : ℝ) * N ^ 2 ≤ η * N ^ 3 := by
    have h1 : 1 ≤ η * s := by
      have : s ^ (P₀.σ - 1) * s = s ^ P₀.σ := by nth_rewrite 2 [← Real.rpow_one s]; rw [← Real.rpow_add spos]; congr 1; ring
      exact (Real.one_le_rpow s1' s0.le).trans (this ▸ mul_le_mul_of_nonneg_right sη spos.le)
    calc (k : ℝ) * N ^ 2 ≤ (k * N ^ 2) * (η * s) := le_mul_of_one_le_right (by positivity) h1
      _ = η * (k * s) * N ^ 2 := by ring
      _ ≤ η * N * N ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ks η0.le) (sq_nonneg _)
      _ = _ := by ring
  have e3 : ((16 + 2112 * P₀.τ) * (3 * ((k : ℝ) + 1)) + (Kb P₀.τ c.cμ + |(R.S n).P.p| + |AA|) * (3 * ((b₀ : ℝ) * r))) * N ^ 2 ≤ E' * (η * N ^ 3) := by
    calc _ ≤ (E' * k) * N ^ 2 := mul_le_mul_of_nonneg_right (by rw [hE']; linarith) (sq_nonneg _)
      _ = E' * (k * N ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left kN E0
  have p : 0 < a ^ 2 * N ^ 3 := by positivity
  have y5' := mul_le_mul_of_nonneg_right y5 (show 0 ≤ N ^ 3 by positivity)
  have fin2 : a ^ 2 * N ^ 3 * v ≤ a ^ 2 * N ^ 3 * (Cq * V3_D.sq z + ε) := by
    rw [hAA] at fin
    linarith
  exact le_of_mul_le_mul_left fin2 p
end FH.KQ
#print axioms FH.KQ.up_j
