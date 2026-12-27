/-
FH.HX_UM: the Jensen step of Lemma G.13, part 2: the exponent of the torus weight at the field `(b e, s)`, and the two inequalities (G26), (G27) for the positive integral, for any prefixes `Φ b s`
that obey (A1) and the bound (C23) of the second differences on a ball. No axioms, no `sorry`.
-/
import FH.HX_UL
import FH.G_Stmt3
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH FH.P
local notation "er" => ENNReal.ofReal

/-! ## the part of (A1) that holds at a nonzero field: size and measurability (no reflection symmetry) -/
structure PotM (ε₀ : ℝ) (Φ : FHG.MPot) : Prop where
  norm : ∃ β : Finset Cell → ℝ, (∀ X h m, |Φ X h m| ≤ β X) ∧ ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ ε₀
  meas : ∀ X w m (n : ℕ) (us : Fin n → List Unit1 × Bool), Measurable fun ts : Fin n → ℝ => Φ X ⟨w, List.ofFn fun i => ⟨ts i, (us i).1, (us i).2⟩⟩ m
section potm
variable {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : PotM ε₀ Φ)
include hΦ
/-- a family of terms of the potential, all of whose nonempty supports meet the finite set `T`: finite partial sums are at most `β_∅ + |T| ε₀` -/
lemma sum_bdM : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ (T : Finset Cell) (h : History) (m : FHG.Marks) (c : Finset Cell → ℝ), (∀ X, |c X| ≤ 1) → (∀ X, X.Nonempty → c X ≠ 0 → ∃ z ∈ T, z ∈ X) →
    ∀ S : Finset (Finset Cell), ∑ X ∈ S, |c X * Φ X h m| ≤ (if c ∅ = 0 then 0 else B0) + T.card * ε₀ := by
  obtain ⟨β, b1, b2⟩ := hΦ.norm
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X ⟨fun _ => .e, []⟩ [])
  refine ⟨β ∅, b0 _, fun T h m c c1 c2 S => ?_⟩
  classical
  have t1 : ∀ X ∈ S, |c X * Φ X h m| ≤ (if X = ∅ then (if c ∅ = 0 then 0 else β ∅) else 0) + ∑ z ∈ T, if z ∈ X then β X else 0 := fun X _ => by
    have p : 0 ≤ ∑ z ∈ T, if z ∈ X then β X else 0 := Finset.sum_nonneg fun z _ => by split_ifs; exacts [b0 X, le_rfl]
    have q : |c X * Φ X h m| ≤ β X := by rw [abs_mul]; exact (mul_le_mul (c1 X) (b1 X h m) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    by_cases h0 : c X = 0
    · rw [h0, zero_mul, abs_zero]; refine add_nonneg ?_ p; split_ifs <;> first | exact le_rfl | exact b0 _
    · rcases X.eq_empty_or_nonempty with rfl | hX
      · rw [if_pos rfl, if_neg h0]; linarith
      · obtain ⟨z, hz, hzX⟩ := c2 X hX h0
        rw [if_neg hX.ne_empty, zero_add]
        refine q.trans ?_
        have := Finset.single_le_sum (f := fun z => if z ∈ X then β X else 0) (fun z _ => by beta_reduce; split_ifs; exacts [b0 X, le_rfl]) hz
        beta_reduce at this; rwa [if_pos hzX] at this
  refine (Finset.sum_le_sum t1).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite_eq']; split_ifs <;> first | exact le_rfl | exact b0 _
  · rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.sum_filter]
    refine le_trans (Finset.sum_le_sum fun X _ => ?_) (b2 z (S.filter fun X => z ∈ X) fun X hX => (Finset.mem_filter.mp hX).2)
    exact le_mul_of_one_le_left (b0 X) (one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (cdiam X); linarith))
lemma sum_okM (T : Finset Cell) (h : History) (m : FHG.Marks) (c : Finset Cell → ℝ) (c1 : ∀ X, |c X| ≤ 1) (c2 : ∀ X, X.Nonempty → c X ≠ 0 → ∃ z ∈ T, z ∈ X) : Summable fun X => c X * Φ X h m := by
  obtain ⟨B0, -, H⟩ := sum_bdM hΦ
  exact (summable_of_sum_le (fun X => abs_nonneg _) (H T h m c c1 c2)).of_abs
lemma phiM {X : Type} [MeasurableSpace X] {L : X → List Timed} (h : TameA L) (Y : Finset Cell) (w : Word) (m : FHG.Marks) : Measurable fun x => Φ Y ⟨w, L x⟩ m :=
  h.fn (F := fun l => Φ Y ⟨w, l⟩ m) fun I hI => by
    have e : ∀ x, (evL I x).map tmd = List.ofFn fun i : Fin I.length => (⟨(I.get i).1 x, (I.get i).2.1, (I.get i).2.2⟩ : Timed) := fun x => by
      unfold evL; rw [List.map_map]; conv_lhs => rw [← List.ofFn_get I]
      rw [List.map_ofFn]; rfl
    simp only [e]
    exact (hΦ.meas Y w m I.length fun i => (I.get i).2).comp (measurable_pi_lambda _ fun i => hI _ (List.get_mem I i))
lemma PhiT_measM (d J : ℕ) (w : Word) {X : Type} [MeasurableSpace X] {L : X → List Timed} (h : TameA L) (m : FHG.Marks) : Measurable fun x => FHG.PhiT Φ d J w (L x) m := by
  simp only [PhiT_eq]
  obtain ⟨L', h', e⟩ := lift_tame d J w h
  simp only [e]
  exact meas_tsum (fun Y => (phiM hΦ h' Y w _).const_mul _) fun x => sum_okM hΦ (FHG.tcells d J) _ _ _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
lemma PhiT_bdM (d J : ℕ) (w : Word) (l : List Timed) (m : FHG.Marks) : |FHG.PhiT Φ d J w l m| ≤ (FHG.tcells d J).card * ε₀ := by
  obtain ⟨B0, -, H⟩ := sum_bdM hΦ
  rw [PhiT_eq]
  have c0 : cT d J ∅ = 0 := by unfold cT; rw [if_neg]; rintro ⟨h, -⟩; exact Finset.not_nonempty_empty h
  have S := sum_okM hΦ (FHG.tcells d J) (FHG.liftH d J w l) (FHG.liftM d J m) _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
  have H' := H (FHG.tcells d J) (FHG.liftH d J w l) (FHG.liftM d J m) _ (cT_le d J) fun Y _ h0 => cT_mem d J Y h0
  rw [if_pos c0, zero_add] at H'
  have a : Summable fun X => ‖cT d J X * Φ X (FHG.liftH d J w l) (FHG.liftM d J m)‖ := S.norm
  exact (norm_tsum_le_tsum_norm a).trans (a.tsum_le_of_sum_le H')
end potm

/-- `∑ log(1 + s w_i)` -/
def Ls (hor : Bool) (s : ℝ) {n : ℕ} (ev : Fin n → FreeEvent) : ℝ := ∑ i, Real.log (1 + s * FHG.skw hor (ev i))
lemma skw4 (hor : Bool) (e : FreeEvent) : |FHG.skw hor e| ≤ 4 := by
  cases e with
  | move x h a b a' b' =>
    have : |a.n - a'.n| ≤ 2 := by cases a <;> cases a' <;> decide
    have t : |((a.n - a'.n : ℤ) : ℝ)| ≤ 2 := by exact_mod_cast this
    unfold FHG.skw; dsimp only
    split_ifs
    · rw [abs_mul, abs_mul, abs_two, abs_neg, abs_one]; linarith
    · rw [abs_mul, abs_mul, abs_two, abs_one]; linarith
    · simp
  | pin x a a' => simp [FHG.skw]
section ls
variable (hor : Bool) {n : ℕ} (ev : Fin n → FreeEvent)
lemma sw_bd {s : ℝ} (hs : |s| ≤ 1 / 8) (e : FreeEvent) : |s * FHG.skw hor e| ≤ 1 / 2 := by
  rw [abs_mul]; nlinarith [skw4 hor e, abs_nonneg s, abs_nonneg (FHG.skw hor e)]
lemma sw_sq (s : ℝ) (e : FreeEvent) : (s * FHG.skw hor e) ^ 2 ≤ 16 * s ^ 2 := by
  have := skw4 hor e
  have q : FHG.skw hor e ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (FHG.skw hor e)]
  rw [mul_pow]; nlinarith [sq_nonneg s]
lemma sum_le_n {f h : Fin n → ℝ} {c : ℝ} (H : ∀ i, f i ≤ h i + c) : ∑ i, f i ≤ ∑ i, h i + c * n := by
  refine (Finset.sum_le_sum fun i _ => H i).trans_eq ?_
  rw [Finset.sum_add_distrib, Finset.sum_const]; simp [mul_comm]
lemma Ls_zero : Ls hor 0 ev = 0 := by unfold Ls; simp
lemma Ls_bd {s : ℝ} (hs : |s| ≤ 1 / 8) : |Ls hor s ev| ≤ 8 * |s| * n := by
  unfold Ls
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => 8 * |s|) fun i _ => ?_).trans_eq (by rw [Finset.sum_const]; simp [mul_comm]))
  have a := sw_bd hor hs (ev i)
  have b : |s * FHG.skw hor (ev i)| ≤ 4 * |s| := by rw [abs_mul]; nlinarith [skw4 hor (ev i), abs_nonneg s]
  have c := log_lo a; have d := log_hi a
  have e := abs_le.mp a; have f := abs_le.mp b
  have g : 2 * (s * FHG.skw hor (ev i)) ^ 2 ≤ |s * FHG.skw hor (ev i)| := by rw [← sq_abs]; nlinarith [abs_nonneg (s * FHG.skw hor (ev i))]
  rw [abs_le]; constructor <;> linarith
/-- interpolation from `0` -/
lemma Ls_int {s l : ℝ} (hs : |s| ≤ 1 / 8) (l0 : 0 ≤ l) (l1 : l ≤ 1) : Ls hor (l * s) ev ≤ l * Ls hor s ev + l * (32 * s ^ 2) * n := by
  unfold Ls; rw [Finset.mul_sum]
  refine sum_le_n fun i => ?_
  have a := sw_bd hor hs (ev i)
  have b : |l * s * FHG.skw hor (ev i)| ≤ 1 / 2 := by rw [mul_assoc, abs_mul, abs_of_nonneg l0]; nlinarith [abs_nonneg (s * FHG.skw hor (ev i))]
  have c := log_hi b; have d := log_lo a; have e := sw_sq hor s (ev i)
  nlinarith
/-- the endpoint `2s` -/
lemma Ls_dbl {s : ℝ} (hs : |s| ≤ 1 / 16) : Ls hor s ev ≤ 1 / 2 * Ls hor (2 * s) ev + 64 * s ^ 2 * n := by
  unfold Ls; rw [Finset.mul_sum]
  refine sum_le_n fun i => ?_
  have a := sw_bd hor (s := s) (by linarith) (ev i)
  have b := sw_bd hor (s := 2 * s) (by rw [abs_mul, abs_two]; linarith) (ev i)
  have c := log_hi a; have d := log_lo b; have e := sw_sq hor (2 * s) (ev i)
  nlinarith
lemma Ls_neg {s : ℝ} (hs : |s| ≤ 1 / 8) : Ls hor s ev + Ls hor (-s) ev ≤ 0 ∧ -(64 * s ^ 2 * n) ≤ Ls hor s ev + Ls hor (-s) ev := by
  unfold Ls; rw [← Finset.sum_add_distrib]
  have K : ∀ i, Real.log (1 + s * FHG.skw hor (ev i)) + Real.log (1 + -s * FHG.skw hor (ev i)) ≤ 0 ∧ -(64 * s ^ 2) ≤ Real.log (1 + s * FHG.skw hor (ev i)) + Real.log (1 + -s * FHG.skw hor (ev i)) := fun i => by
    have a := sw_bd hor hs (ev i)
    have b := sw_bd hor (s := -s) (by rwa [abs_neg]) (ev i)
    have c := log_hi a; have d := log_hi b; have e := log_lo a; have f := log_lo b
    have g := sw_sq hor s (ev i); have h := sw_sq hor (-s) (ev i)
    constructor <;> nlinarith
  refine ⟨Finset.sum_nonpos fun i _ => (K i).1, ?_⟩
  have := sum_le_n (n := n) (f := fun _ => 0) (h := fun i => Real.log (1 + s * FHG.skw hor (ev i)) + Real.log (1 + -s * FHG.skw hor (ev i))) (c := 64 * s ^ 2) fun i => by linarith [(K i).2]
  simp only [Finset.sum_const_zero] at this; linarith
end ls

lemma five {a b E V' q : ℝ} (w1 : V' + 1 ≤ a) (w2 : 1 ≤ a) (w3 : 1 ≤ b) (w4 : q ≤ 2 * b) (e5 : 5 ≤ E) : V' + 2 * q ≤ E * a * b := by
  have h1 := mul_nonneg (sub_nonneg.2 w2) (sub_nonneg.2 w3)
  have h2 : 5 * (a * b) ≤ E * (a * b) := mul_le_mul_of_nonneg_right e5 (mul_nonneg (by linarith) (by linarith))
  have h3 := mul_le_mul_of_nonneg_right w2 (show 0 ≤ b by linarith)
  linarith
section core
variable (P : Params) (g : ℝ) (d J : ℕ) (e : ℝ × ℝ) (hor : Bool) (Φ : ℝ → ℝ → FHG.MPot)
/-- potential of one history -/
def Pt (b s : ℝ) (w : W0 d) (n : ℕ) (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) : ℝ := FHG.PhiT (Φ b s) d J (FHG.perW w) (TH d J (FHG.perW w) ts ev).base FHG.Graph.empty.marks
def Ds (h : Bool) {n : ℕ} (ev : Fin n → FreeEvent) : ℝ := ∑ i, match ev i with
    | .move _ h' a _ a' _ => if h' = h then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0
/-- the exponent of the weight; `th` = tilt of the number of events -/
def EE (b s th : ℝ) : Expo d := fun w n ev ts => P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ + b * (e.1 * Ds true ev + e.2 * Ds false ev) + Pt d J Φ b s w n ev ts + Ls hor s ev + th * n
lemma fe_vec (b s : ℝ) {n : ℕ} (ev : Fin n → FreeEvent) (o : ℝ) : ∑ i, (FHG.fe e hor b s).vec i * current P (FHG.tbox d J) ev o i = b * (e.1 * Ds true ev + e.2 * Ds false ev) := by
  rw [Fin.sum_univ_three]
  show b * e.1 * Ds true ev + b * e.2 * Ds false ev + 0 * _ = _
  ring
lemma Zper_JJ {b s : ℝ} (hs : |s| ≤ 1 / 8) : FHG.Zper P g (FHG.fe e hor b s) (Φ b s) d J = JJ P g d J (EE P d J e hor Φ b s 0) := by
  classical
  unfold FHG.Zper FHG.ZT JJ
  rw [show FHG.er (g ^ (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card * Real.exp (FHG.edgeXT .empty (FHG.fe e hor b s).vec)) = 1 by simp [FHG.edgeXT, FHG.Graph.empty], one_mul, tsum_fintype]
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n => tsum_congr fun ev => lintegral_congr fun ts => ?_
  rw [mul_one]
  show FHG.weightT P g (FHG.fe e hor b s) (Φ b s) (TH d J (FHG.perW w) ts ev) = _
  unfold FHG.weightT wt
  have sk : FHG.skewF (FHG.fe e hor b s) (TH d J (FHG.perW w) ts ev).fl = er (Real.exp (Ls hor s ev)) := by
    unfold FHG.skewF Ls
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Real.exp_log (by linarith [(abs_le.mp (sw_bd hor hs (ev i))).1])]; rfl
  by_cases h : okw d J w ev ts
  · refine (if_pos h).trans (Eq.trans ?_ (if_pos h).symm)
    rw [sk, ← ENNReal.ofReal_mul' (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    show P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ + ∑ i, (FHG.fe e hor b s).vec i * current P (FHG.tbox d J) ev (TH d J (FHG.perW w) ts ev).occ i + Pt d J Φ b s w n ev ts + Ls hor s ev = _
    rw [fe_vec]; unfold EE; ring
  · exact (if_neg h).trans (if_neg h).symm

variable {P g d J e hor Φ}
/-- hypotheses: (A1) on the ball of radius `r`, and (C23), `n = 2` -/
structure Hy (P : Params) (g : ℝ) (d J : ℕ) (e : ℝ × ℝ) (Φ : ℝ → ℝ → FHG.MPot) (ε₀ e2 r : ℝ) : Prop where
  hd : 0 < d
  hJ : 0 < J
  g0 : 0 ≤ g
  g2 : g ≤ 2
  t0 : 0 ≤ P.τ
  mu : |P.μ| ≤ 2
  e1 : |e.1| ≤ 1
  e2' : |e.2| ≤ 1
  r0 : 0 < r
  r1 : r ≤ 1 / 16
  eps : ε₀ ≤ 1
  ok : ∀ b s, b ^ 2 + s ^ 2 ≤ r ^ 2 → PotM ε₀ (Φ b s)
  e20 : 0 ≤ e2
  c23 : ∀ b s b' s', b ^ 2 + s ^ 2 ≤ r ^ 2 → b' ^ 2 + s' ^ 2 ≤ r ^ 2 → (b + b') ^ 2 + (s + s') ^ 2 ≤ r ^ 2 → (b - b') ^ 2 + (s - s') ^ 2 ≤ r ^ 2 → ∀ w n ev ts,
    |Pt d J Φ (b + b') (s + s') w n ev ts + Pt d J Φ (b - b') (s - s') w n ev ts - 2 * Pt d J Φ b s w n ev ts| ≤ e2 * (b' ^ 2 + s' ^ 2) * ((d : ℝ) ^ 2 * J)
variable {ε₀ e2 r : ℝ} (H : Hy P g d J e Φ ε₀ e2 r)
include H
lemma Hy.V1 : (d : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 * J := by
  have : (1:ℝ) ≤ J := by exact_mod_cast H.hJ
  nlinarith [sq_nonneg (d:ℝ)]
lemma Hy.pt {b s : ℝ} (h : b ^ 2 + s ^ 2 ≤ r ^ 2) (w n ev ts) : |Pt d J Φ b s w n ev ts| ≤ (d : ℝ) ^ 2 * J := by
  refine (PhiT_bdM (H.ok b s h) d J _ _ _).trans ?_
  have : ((FHG.tcells d J).card : ℝ) = (d : ℝ) ^ 2 * J := by
    unfold FHG.tcells; rw [Finset.card_product, sites_c H.hd, Int.card_Ico]; push_cast; rw [sub_zero, Int.toNat_natCast]; ring
  rw [this]; exact mul_le_of_le_one_right (by positivity) H.eps
omit H in
lemma abs_of_sq {a r : ℝ} (hr : 0 ≤ r) (h : a ^ 2 ≤ r ^ 2) : |a| ≤ r := abs_le_of_sq_le_sq h hr
lemma Hy.s8 {b s : ℝ} (h : b ^ 2 + s ^ 2 ≤ r ^ 2) : |b| ≤ 1 ∧ |s| ≤ 1 / 16 :=
  ⟨(abs_of_sq H.r0.le (by nlinarith [sq_nonneg s])).trans (by linarith [H.r1]), (abs_of_sq H.r0.le (by nlinarith [sq_nonneg b])).trans H.r1⟩
/-- the exponents are bounded and measurable -/
lemma Hy.nice {b s th : ℝ} (h : b ^ 2 + s ^ 2 ≤ r ^ 2) (t0 : 0 ≤ th) : Nice d (EE P d J e hor Φ b s th) ((4 * P.τ + 1) * ((d : ℝ) ^ 2 * J)) (5 + th) := by
  obtain ⟨b1, s1⟩ := H.s8 h
  refine ⟨fun w n ev => ?_, fun w n ev ts => ?_⟩
  · have hO : Measurable fun ts : Fin n → ℝ => (TH d J (FHG.perW w) ts ev).occ := (acts_tame d J _ ev).occ _ (fun v => (count (FHG.tbox d 1).sites v : ℝ)) 0 J
    exact ((((hO.const_mul _).add_const _).add (PhiT_measM (H.ok b s h) d J (FHG.perW w) (base_tame d J _ ev) _)).add_const _).add_const _
  · have o := occ_bd d J (FHG.perW w) ts ev
    rw [sites_c H.hd] at o; push_cast at o
    have p := H.pt h w n ev ts
    have x1 : |Ds true ev| ≤ 2 * n := disp_bd ev true
    have x2 : |Ds false ev| ≤ 2 * n := disp_bd ev false
    have l := Ls_bd hor ev (s := s) (by linarith)
    have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    have a1 : |P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ| ≤ 4 * P.τ * ((d : ℝ) ^ 2 * J) := by
      rw [abs_mul, abs_mul, abs_of_nonneg H.t0]
      calc P.τ * |P.μ| * |(TH d J (FHG.perW w) ts ev).occ| ≤ P.τ * 2 * (2 * (d * d) * J) := by gcongr; exacts [mul_nonneg H.t0 (by norm_num), H.t0, H.mu]
        _ = _ := by ring
    have a2 : |b * (e.1 * Ds true ev + e.2 * Ds false ev)| ≤ 4 * n := by
      rw [abs_mul]
      have : |e.1 * Ds true ev + e.2 * Ds false ev| ≤ 4 * n := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have q1 := mul_le_mul H.e1 x1 (abs_nonneg _) zero_le_one
        have q2 := mul_le_mul H.e2' x2 (abs_nonneg _) zero_le_one
        linarith
      calc _ ≤ 1 * (4 * (n:ℝ)) := mul_le_mul b1 this (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    have a3 : |Ls hor s ev| ≤ 1 * n := l.trans (mul_le_mul_of_nonneg_right (by linarith) n0)
    have a4 : |th * n| = th * n := abs_of_nonneg (mul_nonneg t0 n0)
    unfold EE
    refine (abs_add_le _ _).trans ?_
    have := (abs_add_le (P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ + b * (e.1 * Ds true ev + e.2 * Ds false ev) + Pt d J Φ b s w n ev ts) (Ls hor s ev))
    have := (abs_add_le (P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ + b * (e.1 * Ds true ev + e.2 * Ds false ev)) (Pt d J Φ b s w n ev ts))
    have := (abs_add_le (P.τ * P.μ * (TH d J (FHG.perW w) ts ev).occ) (b * (e.1 * Ds true ev + e.2 * Ds false ev)))
    rw [a4]; nlinarith
/-- constant of the number of events -/
def CT (τ : ℝ) : ℝ := 2 * (4 * τ + 1) + 2 + 2112 * τ * Real.exp 6
omit H in
lemma CT_pos {τ : ℝ} (h : 0 ≤ τ) : 0 < CT τ := by unfold CT; positivity
/-- tilting the number of events by `th ≤ 1` costs `th C V` -/
lemma Hy.tail {b s th : ℝ} (h : b ^ 2 + s ^ 2 ≤ r ^ 2) (t0 : 0 ≤ th) (t1 : th < 1) :
    LL P g d J (EE P d J e hor Φ b s th) ≤ LL P g d J (EE P d J e hor Φ b s 0) + th * (CT P.τ * ((d : ℝ) ^ 2 * J)) := by
  rcases t0.eq_or_lt with rfl | tp
  · simp
  have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) h t0) (H.nice (hor := hor) h le_rfl) (H.nice (hor := hor) h zero_le_one) (α := 1 - th) (β := th) (k := 0) (by linarith) tp (by ring) fun w n ev ts => by
    unfold EE; linarith
  have u := LL_up (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) h zero_le_one)
  have l := LL_lo (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) h le_rfl)
  rw [abs_of_nonneg H.t0, show (5:ℝ) + 1 = 6 by norm_num] at u
  have : LL P g d J (EE P d J e hor Φ b s 1) - LL P g d J (EE P d J e hor Φ b s 0) ≤ CT P.τ * ((d : ℝ) ^ 2 * J) := by unfold CT; nlinarith [H.V1]
  nlinarith
/-- **(G26)** for the positive integral -/
lemma Hy.g26 {b : ℝ} (h : b ^ 2 ≤ r ^ 2) : LL P g d J (EE P d J e hor Φ 0 0 0) ≤ (LL P g d J (EE P d J e hor Φ b 0 0) + LL P g d J (EE P d J e hor Φ (-b) 0 0)) / 2 + e2 * b ^ 2 / 2 * ((d : ℝ) ^ 2 * J) := by
  have r2 := sq_nonneg r
  have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) (b := 0) (s := 0) (by simpa using r2) le_rfl) (H.nice (hor := hor) (b := b) (s := 0) (by simpa using h) le_rfl) (H.nice (hor := hor) (b := -b) (s := 0) (by simpa using h) le_rfl)
    (α := 1 / 2) (β := 1 / 2) (k := e2 * b ^ 2 / 2 * ((d : ℝ) ^ 2 * J)) (by norm_num) (by norm_num) (by norm_num) fun w n ev ts => by
      have := (abs_le.mp (H.c23 0 0 b 0 (by simpa using r2) (by simpa using h) (by simpa using h) (by simpa using h) w n ev ts)).1
      simp only [zero_add, zero_sub, neg_zero, zero_pow two_ne_zero, add_zero] at this
      unfold EE; simp only [Ls_zero]; nlinarith
  linarith

/-! ### differentiability in `s` at `s = 0` -/
/-- interpolation of the potential in `s` -/
lemma Hy.pint {b t l : ℝ} (h : b ^ 2 + t ^ 2 ≤ r ^ 2) (l0 : 0 ≤ l) (l1 : l ≤ 1) (w n ev ts) :
    Pt d J Φ b (l * t) w n ev ts ≤ (1 - l) * Pt d J Φ b 0 w n ev ts + l * Pt d J Φ b t w n ev ts + l * (e2 / 2 * t ^ 2 * ((d : ℝ) ^ 2 * J)) ∧
    (1 - l) * Pt d J Φ b 0 w n ev ts + l * Pt d J Φ b t w n ev ts ≤ Pt d J Φ b (l * t) w n ev ts + l * (e2 / 2 * t ^ 2 * ((d : ℝ) ^ 2 * J)) := by
  have V0 : 0 ≤ (d : ℝ) ^ 2 * J := by positivity
  have inb : ∀ x : ℝ, |x| ≤ |t| → b ^ 2 + x ^ 2 ≤ r ^ 2 := fun x hx => by have := sq_le_sq.mpr hx; linarith
  have B : ∀ x : ℝ, |x| ≤ |t| → |Pt d J Φ b x w n ev ts| ≤ (d : ℝ) ^ 2 * J := fun x hx => H.pt (inb x hx) w n ev ts
  have S : ∀ x k : ℝ, |x + k| ≤ |t| → |x - k| ≤ |t| → |Pt d J Φ b (x + k) w n ev ts + Pt d J Φ b (x - k) w n ev ts - 2 * Pt d J Φ b x w n ev ts| ≤ e2 * k ^ 2 * ((d : ℝ) ^ 2 * J) := fun x k h1 h2 => by
    have a1 := abs_le.mp h1; have a2 := abs_le.mp h2
    have x1 : |x| ≤ |t| := by rw [abs_le]; constructor <;> linarith
    have k1 : |k| ≤ |t| := by rw [abs_le]; constructor <;> linarith
    have := H.c23 b x 0 k (inb x x1) (by have := inb k k1; nlinarith [sq_nonneg b]) (by simpa using inb _ h1) (by simpa using inb _ h2) w n ev ts
    simpa using this
  have c0 : 0 ≤ e2 * ((d : ℝ) ^ 2 * J) / 2 := by have := mul_nonneg H.e20 V0; linarith
  have ll : e2 * ((d : ℝ) ^ 2 * J) / 2 * l * (1 - l) * t ^ 2 ≤ l * (e2 / 2 * t ^ 2 * ((d : ℝ) ^ 2 * J)) := by
    have : 0 ≤ e2 * ((d : ℝ) ^ 2 * J) / 2 * t ^ 2 * (l * l) := by positivity
    linarith
  constructor
  · have := interp (f := fun x => Pt d J Φ b x w n ev ts) (c := e2 * ((d : ℝ) ^ 2 * J) / 2) B (fun x k h1 h2 => by have := (abs_le.mp (S x k h1 h2)).1; dsimp only; linarith) l0 l1
    dsimp only at this; linarith
  · have := interp (f := fun x => -Pt d J Φ b x w n ev ts) (c := e2 * ((d : ℝ) ^ 2 * J) / 2) (fun x hx => by rw [abs_neg]; exact B x hx) (fun x k h1 h2 => by have := (abs_le.mp (S x k h1 h2)).2; dsimp only; linarith) l0 l1
    dsimp only at this; linarith
set_option maxHeartbeats 1000000 in
/-- `log Z` is differentiable in the skew field at `s = 0` -/
lemma Hy.diff {b : ℝ} (h : 2 * b ^ 2 ≤ r ^ 2) : ∃ D, HasDerivAt (fun s => LL P g d J (EE P d J e hor Φ b s 0)) D 0 := by
  set V : ℝ := (d : ℝ) ^ 2 * J with hV
  have V0 : 0 ≤ V := by positivity
  have C0 := CT_pos H.t0
  have r2 : 0 < r / 2 := by have := H.r0; linarith
  have inb : ∀ t : ℝ, |t| ≤ r / 2 → b ^ 2 + t ^ 2 ≤ r ^ 2 := fun t ht => by
    have := sq_le_sq' (by linarith [(abs_le.mp ht).1] : -(r/2) ≤ t) (abs_le.mp ht).2; nlinarith [sq_nonneg r]
  have b0 : b ^ 2 + 0 ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b]
  have t8 : ∀ t : ℝ, |t| ≤ r / 2 → |t| ≤ 1 / 32 := fun t ht => by linarith [H.r1]
  have sq32 : ∀ t : ℝ, |t| ≤ r / 2 → t ^ 2 ≤ 1 / 1024 := fun t ht => by
    rw [← sq_abs]; have := t8 t ht; nlinarith [abs_nonneg t]
  set u : ℝ → ℝ := fun s => LL P g d J (EE P d J e hor Φ b s 0) with hu
  -- Lipschitz constant of the potential at `0`
  set D0 : ℝ := (2 * V + e2 / 2 * (r / 2) ^ 2 * V) / (r / 2) with hD0
  have D00 : 0 ≤ D0 := by have := H.e20; positivity
  have lip : ∀ t : ℝ, |t| ≤ r / 2 → ∀ w n ev ts, |Pt d J Φ b t w n ev ts - Pt d J Φ b 0 w n ev ts| ≤ |t| * D0 := fun t ht w n ev ts => by
    have aux : ∀ t', |t'| = r / 2 → ∀ l, 0 ≤ l → l ≤ 1 → |Pt d J Φ b (l * t') w n ev ts - Pt d J Φ b 0 w n ev ts| ≤ l * (2 * V + e2 / 2 * (r / 2) ^ 2 * V) := fun t' h' l l0 l1 => by
      obtain ⟨a1, a2⟩ := H.pint (inb t' h'.le) l0 l1 w n ev ts
      have p1 := abs_le.mp (H.pt (inb t' h'.le) w n ev ts); have p2 := abs_le.mp (H.pt b0 w n ev ts)
      rw [← sq_abs t', h'] at a1 a2
      have q1 := mul_le_mul_of_nonneg_left (show Pt d J Φ b t' w n ev ts - Pt d J Φ b 0 w n ev ts ≤ 2 * V by linarith) l0
      have q2 := mul_le_mul_of_nonneg_left (show -(2 * V) ≤ Pt d J Φ b t' w n ev ts - Pt d J Φ b 0 w n ev ts by linarith) l0
      rw [abs_le]; constructor <;> linarith
    have l1 : |t| / (r / 2) ≤ 1 := (div_le_one r2).2 ht
    have l0 : 0 ≤ |t| / (r / 2) := by positivity
    have e3 : |t| / (r / 2) * (2 * V + e2 / 2 * (r / 2) ^ 2 * V) = |t| * D0 := by rw [hD0]; field_simp
    rw [← e3]
    rcases abs_cases t with ⟨h1, -⟩ | ⟨h1, -⟩
    · have := aux (r / 2) (abs_of_pos r2) _ l0 l1; rwa [div_mul_cancel₀ _ r2.ne', show Pt d J Φ b |t| w n ev ts = Pt d J Φ b t w n ev ts by rw [h1]] at this
    · have := aux (-(r / 2)) (by rw [abs_neg, abs_of_pos r2]) _ l0 l1; rwa [mul_neg, div_mul_cancel₀ _ r2.ne', show Pt d J Φ b (-|t|) w n ev ts = Pt d J Φ b t w n ev ts by rw [h1, neg_neg]] at this
  -- upper second difference
  set B2 : ℝ := 2 + e2 * V + 2 * D0 with hB2
  let k : Expo d := fun w n ev ts => EE P d J e hor Φ b 0 16 w n ev ts + B2
  set Z0 := (JJ P g d J (EE P d J e hor Φ b 0 0)).toReal with hZ0
  set Zk := (JJ P g d J k).toReal with hZk
  have n0 := H.nice (hor := hor) b0 (le_refl (0:ℝ))
  have nk : Nice d k ((4 * P.τ + 1) * ((d : ℝ) ^ 2 * J) + |B2|) (5 + 16) := by
    have := H.nice (hor := hor) b0 (show (0:ℝ) ≤ 16 by norm_num)
    exact ⟨fun w n ev => (this.meas w n ev).add_const _, fun w n ev ts => (abs_add_le _ _).trans (by linarith [this.bd w n ev ts])⟩
  obtain ⟨z1, z2⟩ := JJ_ne (P := P) H.hd H.hJ H.g0 H.g2 n0
  obtain ⟨k1, k2⟩ := JJ_ne (P := P) H.hd H.hJ H.g0 H.g2 nk
  have A0 : ∀ e, 0 ≤ amplitude P g e := fun e => by
    have := H.t0; have := H.g0
    cases e with
    | move x h a b a' b' => show 0 ≤ P.τ / 2; positivity
    | pin x a a' => show 0 ≤ Real.sqrt 2 * g * P.τ; positivity
  have up : ∀ t : ℝ, |t| ≤ r / 2 → u t + u (-t) ≤ 2 * u 0 + Zk / Z0 * t ^ 2 := fun t ht => by
    have ht' : |-t| ≤ r / 2 := by rwa [abs_neg]
    have nt := H.nice (hor := hor) (inb t ht) (le_refl (0:ℝ))
    have nt' := H.nice (hor := hor) (inb (-t) ht') (le_refl (0:ℝ))
    have S := JJ_add (P := P) (g := g) (J := J) nt n0 (f := EE P d J e hor Φ b (-t) 0) (k := k) (c1 := 2) (c2 := t ^ 2) (by norm_num) (sq_nonneg t) (fun w n ev ts => by
      set x := EE P d J e hor Φ b t 0 w n ev ts - EE P d J e hor Φ b 0 0 w n ev ts with hx
      set y := EE P d J e hor Φ b (-t) 0 w n ev ts - EE P d J e hor Φ b 0 0 w n ev ts with hy
      have xe : x = (Pt d J Φ b t w n ev ts - Pt d J Φ b 0 w n ev ts) + Ls hor t ev := by rw [hx]; unfold EE; rw [Ls_zero]; ring
      have ye : y = (Pt d J Φ b (-t) w n ev ts - Pt d J Φ b 0 w n ev ts) + Ls hor (-t) ev := by rw [hy]; unfold EE; rw [Ls_zero]; ring
      have nn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      set K := D0 + 8 * n with hK
      have K0 : 0 ≤ K := by positivity
      have xb : |x| ≤ |t| * K := by
        rw [xe]; refine (abs_add_le _ _).trans ?_
        have := lip t ht w n ev ts; have := Ls_bd hor ev (s := t) (by linarith [t8 t ht]); rw [hK]; nlinarith
      have yb : |y| ≤ |t| * K := by
        rw [ye]; refine (abs_add_le _ _).trans ?_
        have := lip (-t) ht' w n ev ts; have := Ls_bd hor ev (s := -t) (by linarith [t8 _ ht']); rw [abs_neg] at *; rw [hK]; nlinarith
      have xy : x + y ≤ e2 * t ^ 2 * V := by
        have := (abs_le.mp (H.c23 b 0 0 t b0 (by have := inb t ht; nlinarith [sq_nonneg b]) (by simpa using inb t ht) (by simpa using inb t ht) w n ev ts)).2
        simp only [add_zero, zero_add, sub_zero, zero_sub, zero_pow two_ne_zero] at this
        have := (Ls_neg hor ev (s := t) (by linarith [t8 t ht])).1
        rw [xe, ye]; linarith
      have t1 : |t| ≤ 1 := by linarith [t8 t ht]
      have one : ∀ z : ℝ, |z| ≤ |t| * K → z ^ 2 * Real.exp |z| ≤ t ^ 2 * (K ^ 2 * Real.exp K) := fun z hz => by
        have a1 : z ^ 2 ≤ t ^ 2 * K ^ 2 := by rw [← sq_abs z, ← sq_abs t, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
        have a2 : Real.exp |z| ≤ Real.exp K := Real.exp_le_exp.mpr (hz.trans (mul_le_of_le_one_left K0 t1))
        calc _ ≤ t ^ 2 * K ^ 2 * Real.exp K := mul_le_mul a1 a2 (Real.exp_pos _).le (by positivity)
          _ = _ := by ring
      have E1 := exp_two x; have E2 := exp_two y
      have O1 := one x xb; have O2 := one y yb
      have K2 : K ^ 2 ≤ 2 * Real.exp K := by have := Real.quadratic_le_exp_of_nonneg K0; nlinarith
      have big : e2 * V + 2 * (K ^ 2 * Real.exp K) ≤ Real.exp (16 * n + B2) := by
        have e5 : (5:ℝ) ≤ Real.exp 2 := by have := Real.quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 2 by norm_num); linarith
        have W0 : 0 ≤ e2 * V := mul_nonneg H.e20 V0
        have w1 := Real.add_one_le_exp (e2 * V)
        have w2 := Real.one_le_exp W0
        have w3 : 1 ≤ Real.exp (2 * K) := Real.one_le_exp (by positivity)
        have w4 : K ^ 2 * Real.exp K ≤ 2 * Real.exp (2 * K) := by
          rw [two_mul K, Real.exp_add K K]; nlinarith [mul_le_mul_of_nonneg_right K2 (Real.exp_pos K).le]
        rw [show 16 * (n:ℝ) + B2 = 2 + e2 * V + 2 * K by rw [hB2, hK]; ring, Real.exp_add (2 + e2 * V) (2 * K), Real.exp_add 2 (e2 * V)]
        exact five w1 w2 w3 w4 e5
      have sum : Real.exp x + Real.exp y ≤ 2 + t ^ 2 * Real.exp (16 * n + B2) := by nlinarith [mul_le_mul_of_nonneg_left big (sq_nonneg t)]
      have m := mul_le_mul_of_nonneg_left sum (Real.exp_pos (EE P d J e hor Φ b 0 0 w n ev ts)).le
      rw [mul_add, ← Real.exp_add, ← Real.exp_add] at m
      have ex : EE P d J e hor Φ b 0 0 w n ev ts + x = EE P d J e hor Φ b t 0 w n ev ts := by rw [hx]; ring
      have ey : EE P d J e hor Φ b 0 0 w n ev ts + y = EE P d J e hor Φ b (-t) 0 w n ev ts := by rw [hy]; ring
      have ek : k w n ev ts = EE P d J e hor Φ b 0 0 w n ev ts + (16 * n + B2) := by simp only [k]; unfold EE; ring
      rw [ex, ey] at m; rw [ek, Real.exp_add]; linarith) A0
    obtain ⟨p1, p2⟩ := JJ_ne (P := P) H.hd H.hJ H.g0 H.g2 nt
    obtain ⟨q1, q2⟩ := JJ_ne (P := P) H.hd H.hJ H.g0 H.g2 nt'
    have S' := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top z1, ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1⟩) S
    rw [ENNReal.toReal_add p1 q1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top z1) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top k1), ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (sq_nonneg t)] at S'
    -- `log a ≤ log z + a/z - 1`
    have lg : ∀ a : ℝ, 0 < a → Real.log a ≤ Real.log Z0 + a / Z0 - 1 := fun a ha => by
      have := Real.log_le_sub_one_of_pos (div_pos ha z2); rw [Real.log_div ha.ne' z2.ne'] at this; linarith
    have l1 := lg _ p2; have l2 := lg _ q2
    have : ((JJ P g d J (EE P d J e hor Φ b t 0)).toReal + (JJ P g d J (EE P d J e hor Φ b (-t) 0)).toReal) / Z0 ≤ 2 + Zk / Z0 * t ^ 2 := by
      have z2' : Z0 ≠ 0 := z2.ne'
      rw [div_le_iff₀ (show 0 < Z0 from z2)]; refine S'.trans_eq ?_
      show 2 * Z0 + t ^ 2 * Zk = _; field_simp
    rw [add_div] at this
    show Real.log _ + Real.log _ ≤ 2 * Real.log _ + _
    linarith
  -- the three estimates
  set K : ℝ := Zk / Z0 + 64 * (CT P.τ * V) + e2 * V with hKd
  have Kz : 0 ≤ Zk / Z0 := div_nonneg k2.le z2.le
  have Kc : 0 ≤ CT P.τ * V := mul_nonneg C0.le V0
  have Ke : 0 ≤ e2 * V := mul_nonneg H.e20 V0
  refine diff0 (u := u) (K := K) (r := r / 2) (by linarith) r2 (fun t l ht l0 l1 => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · have tb := inb t ht
    have tl : b ^ 2 + (l * t) ^ 2 ≤ r ^ 2 := by
      have : (l * t) ^ 2 ≤ t ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      linarith
    have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) tl le_rfl) n0 (H.nice (hor := hor) tb (show 0 ≤ 32 * t ^ 2 by positivity)) (α := 1 - l) (β := l) (k := l * (e2 / 2 * t ^ 2 * V)) (by linarith) l0 (by ring) fun w n ev ts => by
      have a1 := (H.pint tb l0.le l1.le w n ev ts).1
      have a2 := Ls_int hor ev (s := t) (by linarith [t8 t ht]) l0.le l1.le
      unfold EE; rw [Ls_zero]; linarith
    have T := mul_le_mul_of_nonneg_left (H.tail (hor := hor) tb (show 0 ≤ 32 * t ^ 2 by positivity) (by linarith [sq32 t ht])) l0.le
    have : l * (32 * t ^ 2 * (CT P.τ * V) + e2 / 2 * t ^ 2 * V) ≤ l * (K * t ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ l0.le
      have := mul_nonneg Kz (sq_nonneg t); have := mul_nonneg Kc (sq_nonneg t); have := mul_nonneg Ke (sq_nonneg t)
      rw [hKd]; linarith
    simp only [hu]; linarith
  · have := mul_nonneg Kc (sq_nonneg t); have := mul_nonneg Ke (sq_nonneg t)
    have := up t ht; rw [hKd]; linarith
  · have ht' : |-t| ≤ r / 2 := by rwa [abs_neg]
    have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 n0 (H.nice (hor := hor) (inb t ht) (show 0 ≤ 64 * t ^ 2 by positivity)) (H.nice (hor := hor) (inb _ ht') le_rfl) (α := 1 / 2) (β := 1 / 2) (k := e2 / 2 * t ^ 2 * V) (by norm_num) (by norm_num) (by norm_num) fun w n ev ts => by
      have a1 := (abs_le.mp (H.c23 b 0 0 t b0 (by have := inb t ht; nlinarith [sq_nonneg b]) (by simpa using inb t ht) (by simpa using inb t ht) w n ev ts)).1
      simp only [add_zero, zero_add, sub_zero, zero_sub, zero_pow two_ne_zero] at a1
      have a2 := (Ls_neg hor ev (s := t) (by linarith [t8 t ht])).2
      unfold EE; rw [Ls_zero]; linarith
    have T := H.tail (hor := hor) (inb t ht) (show 0 ≤ 64 * t ^ 2 by positivity) (by linarith [sq32 t ht])
    have := mul_nonneg Kz (sq_nonneg t)
    simp only [hu]; rw [hKd]; linarith
/-- **(G27)** for the positive integral -/
lemma Hy.g27 {b s : ℝ} (h : 4 * (b ^ 2 + s ^ 2) ≤ r ^ 2) : LL P g d J (EE P d J e hor Φ b 0 0) + s * deriv (fun s => LL P g d J (EE P d J e hor Φ b s 0)) 0 ≤
    (LL P g d J (EE P d J e hor Φ (2 * b) 0 0) + LL P g d J (EE P d J e hor Φ 0 (2 * s) 0)) / 2 + (96 * CT P.τ * s ^ 2 + e2 * (b ^ 2 + s ^ 2)) * ((d : ℝ) ^ 2 * J) := by
  set V : ℝ := (d : ℝ) ^ 2 * J with hV
  have V0 : 0 ≤ V := by positivity
  have b2 := sq_nonneg b; have s2 := sq_nonneg s
  have h0 : b ^ 2 + s ^ 2 ≤ r ^ 2 := by linarith
  have h1 : b ^ 2 + 0 ^ 2 ≤ r ^ 2 := by linarith
  have h2 : (2 * b) ^ 2 + 0 ^ 2 ≤ r ^ 2 := by linarith
  have h3 : 0 ^ 2 + (2 * s) ^ 2 ≤ r ^ 2 := by linarith
  have ss := (H.s8 h3).2
  rw [abs_mul, abs_two] at ss
  have sm : 192 * s ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s]
  set R := (LL P g d J (EE P d J e hor Φ (2 * b) 0 0) + LL P g d J (EE P d J e hor Φ 0 (2 * s) 0)) / 2 + (96 * CT P.τ * s ^ 2 + e2 * (b ^ 2 + s ^ 2)) * V with hR
  set u : ℝ → ℝ := fun s => LL P g d J (EE P d J e hor Φ b s 0) with hu
  -- intermediate exponent
  let G : Expo d := fun w n ev ts => 1 / 2 * EE P d J e hor Φ (2 * b) 0 (192 * s ^ 2) w n ev ts + 1 / 2 * EE P d J e hor Φ 0 (2 * s) 0 w n ev ts
  have nb := H.nice (hor := hor) h2 (show 0 ≤ 192 * s ^ 2 by positivity)
  have ns := H.nice (hor := hor) h3 (le_refl (0:ℝ))
  have nG : Nice d G ((4 * P.τ + 1) * V) (5 + 192 * s ^ 2) := ⟨fun w n ev => ((nb.meas w n ev).const_mul _).add ((ns.meas w n ev).const_mul _), fun w n ev ts => by
    have x := abs_le.mp (nb.bd w n ev ts); have y := abs_le.mp (ns.bd w n ev ts)
    have : 0 ≤ 192 * s ^ 2 * (n:ℝ) := by positivity
    simp only [G]; rw [abs_le]; constructor <;> linarith⟩
  have LG : LL P g d J G ≤ (LL P g d J (EE P d J e hor Φ (2 * b) 0 0) + LL P g d J (EE P d J e hor Φ 0 (2 * s) 0)) / 2 + 96 * CT P.τ * s ^ 2 * V := by
    have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 nG nb ns (α := 1 / 2) (β := 1 / 2) (k := 0) (by norm_num) (by norm_num) (by norm_num) fun w n ev ts => by simp only [G]; linarith
    have := H.tail (hor := hor) h2 (show 0 ≤ 192 * s ^ 2 by positivity) sm
    linarith
  have key : ∀ l : ℝ, 0 < l → l < 1 → u (l * s) ≤ (1 - l) * u 0 + l * R := fun l l0 l1 => by
    have hl : b ^ 2 + (l * s) ^ 2 ≤ r ^ 2 := by
      have : (l * s) ^ 2 ≤ s ^ 2 := by rw [mul_pow]; exact mul_le_of_le_one_left s2 (by nlinarith)
      linarith
    have A := LL_hol (P := P) H.hd H.hJ H.g0 H.g2 (H.nice (hor := hor) hl le_rfl) (H.nice (hor := hor) h1 le_rfl) nG (α := 1 - l) (β := l) (k := l * (e2 * (b ^ 2 + s ^ 2) * V)) (by linarith) l0 (by ring) fun w n ev ts => by
      have a1 := (H.pint h0 l0.le l1.le w n ev ts).1
      have a2 := Ls_int hor ev (s := s) (by linarith) l0.le l1.le
      have a3 := (abs_le.mp (H.c23 b s b (-s) h0 (by simpa using h0) (by rw [add_neg_cancel, ← two_mul]; exact h2) (by rw [sub_self, sub_neg_eq_add, ← two_mul]; exact h3) w n ev ts)).1
      rw [add_neg_cancel, ← two_mul, sub_self, sub_neg_eq_add, ← two_mul, neg_sq] at a3
      have a4 := Ls_dbl hor ev (s := s) (by linarith)
      have a5 := mul_le_mul_of_nonneg_left (show Pt d J Φ b s w n ev ts ≤ 1 / 2 * Pt d J Φ (2 * b) 0 w n ev ts + 1 / 2 * Pt d J Φ 0 (2 * s) w n ev ts + 1 / 2 * (e2 * (b ^ 2 + s ^ 2) * V) by linarith) l0.le
      have a6 := mul_le_mul_of_nonneg_left a4 l0.le
      have a7 : e2 / 2 * s ^ 2 * V ≤ 1 / 2 * (e2 * (b ^ 2 + s ^ 2) * V) := by have := mul_nonneg (mul_nonneg H.e20 b2) V0; linarith
      have a8 := mul_le_mul_of_nonneg_left a7 l0.le
      simp only [G]; unfold EE; rw [Ls_zero]; linarith
    have := mul_le_mul_of_nonneg_left LG l0.le
    simp only [hu]; rw [hR]; linarith
  obtain ⟨D, hD⟩ := H.diff (hor := hor) (b := b) (by linarith)
  rw [hD.deriv]
  have cmp : HasDerivAt (fun l : ℝ => u (l * s)) (s * D) 0 := by
    have : HasDerivAt u D (0 * s) := by rw [zero_mul]; exact hD
    have := this.comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).mul_const s)
    simpa [mul_comm] using this
  have lim := cmp.tendsto_slope_zero_right
  have : s * D ≤ R - u 0 := by
    refine le_of_tendsto lim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with l hl
    rw [zero_add, zero_mul, smul_eq_mul, inv_mul_le_iff₀ hl.1]
    have := key l hl.1 hl.2; linarith
  linarith
end core
end FH.HX.U
#print axioms FH.HX.U.Hy.g26
#print axioms FH.HX.U.Hy.g27
#print axioms FH.HX.U.Zper_JJ
