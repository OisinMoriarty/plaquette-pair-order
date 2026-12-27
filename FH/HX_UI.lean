/-
FH.HX_UI: tools for Theorems G.5, G.6 on the definite model: the layer on a torus is `H_μ` (`cx_tor`); a spin field on small sides (`up_small`) and from (Z1) (`up_Z1`);
the energy of a fully successful trial vector (`lft_en`); gain of a pin from a vector with order (`pinGain`); the abstract subgradient argument (`sub_core`).
-/
import FH.HX_UH

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

/-! ## subgradients -/
/-- two-sided quadratic bounds with some slope `k` hold with every subgradient `m` -/
lemma sub_core {f : ℝ → ℝ} {c C K k m ω v : ℝ} (hc : 0 < c) (hC : 0 ≤ C) (hK : 0 ≤ K) (hω : 0 < ω)
    (s1 : m * ω ≤ f ω) (s2 : m * (-ω) ≤ f (-ω)) (u1 : f ω - k * ω ≤ C * ω^2 + K * ω^2) (u2 : f (-ω) - k * (-ω) ≤ C * ω^2 + K * ω^2)
    (hl : c * v^2 - K * ω^2 ≤ f v - k * v) (hu : f v - k * v ≤ C * v^2 + K * ω^2) :
    c / 2 * v^2 - (K + (C+K)^2 / (2*c)) * ω^2 ≤ f v - m * v ∧ f v - m * v ≤ (C + c/2) * v^2 + (K + (C+K)^2 / (2*c)) * ω^2 := by
  have d : |m - k| ≤ (C + K) * ω := by
    rw [abs_le]; constructor
    · have : 0 ≤ ω * ((m - k) + (C+K) * ω) := by nlinarith
      have := nonneg_of_mul_nonneg_right this hω; linarith
    · have : 0 ≤ ω * ((C+K) * ω - (m - k)) := by nlinarith
      have := nonneg_of_mul_nonneg_right this hω; linarith
  have a : |(m - k) * v| ≤ c/2 * v^2 + (C+K)^2 / (2*c) * ω^2 := by
    rw [abs_mul]; refine (mul_le_mul_of_nonneg_right d (abs_nonneg v)).trans ?_
    have : 0 ≤ (c * |v| - (C+K) * ω)^2 / (2*c) := by positivity
    have e : (c * |v| - (C+K) * ω)^2 / (2*c) = c/2 * |v|^2 + (C+K)^2 / (2*c) * ω^2 - (C + K) * ω * |v| := by field_simp; ring
    rw [e, sq_abs] at this; linarith
  obtain ⟨a1, a2⟩ := abs_le.mp a
  have e : f v - m * v = f v - k * v - (m - k) * v := by ring
  rw [e, add_mul K, add_mul C]; constructor <;> linarith

/-! ## the layer on a torus -/
section lay
variable {D : Local}
lemma cx_tor (ε μ g : ℝ) (n : ℕ) (h4 : 4 ≤ n+1) : cx ((layP D ε (FHG.tor (n+1))).K μ 0 g) = Hmu D (n+1) ε μ - (g:ℂ) • (pins D : Matrix (HI.Site (n+1) → Loc) (HI.Site (n+1) → Loc) ℂ) := by
  have a := KP_Hmu D ε μ 0 n h4
  rw [zero_div, add_zero] at a
  rw [← a, cx_K]; unfold gK FH.P.KP FH.P.HP
  rw [fl_sum]
  have t : tiltB (FHG.tor (n+1)) { v := 0 } = Pm.z0 := tilt0 _
  rw [t]; simp only [zero_div, add_zero, Complex.ofReal_zero, zero_smul, neg_add, neg_neg, neg_zero]
  push_cast; rw [neg_smul]
lemma pr0_tor (ε μ g : ℝ) (n : ℕ) (h4 : 4 ≤ n+1) : (layP D ε (FHG.tor (n+1))).pr0 μ 0 g = -(gs (Hmu D (n+1) ε μ - (g:ℂ) • (pins D : FOp (n+1))) / Nn (n+1)) := by
  have e : (FHG.tor (n+1)).N = Nn (n+1) := by unfold FHG.Shape.N Nn FHG.tor; push_cast; ring
  rw [pr0_E, ← e]; unfold Esh Pm.gE; rw [← cx_K, cx_tor ε μ g n h4]
include D in
/-- a spin field costs `O(ε²)` for each site: failures are rare in the minimisers -/
lemma up_small (hD : D.Good) {ε μ u : ℝ} (hR : Rng D ε μ u 0) {s : FHG.Shape} (hs : s.Ok) :
    |(layP D ε s).pr0 μ u 0 - (layP D ε s).pr0 μ 0 0| ≤ 4 * |u| * (cR D * ε^2) := by
  have hR0 : Rng D ε μ 0 0 := ⟨hR.s, hR.e0, hR.mm, le_rfl, zero_le_one, by rw [abs_zero]; have := g_ps hD; have := hR.e0; positivity⟩
  haveI : Nonempty (s.V → Loc) := ⟨fun _ _ => false⟩
  have cS : (Fintype.card s.V : ℝ) = s.N := by unfold FHG.Shape.N; rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; push_cast; ring
  have N0 := N_pos hs
  have key : ∀ u1 u2 : ℝ, |u2 - u1| = |u| → Rng D ε μ u1 0 → Esh D ε μ u2 0 s ≤ Esh D ε μ u1 0 s + 4 * |u| * (cR D * ε^2) * s.N := fun u1 u2 hu h1 => by
    have E1 : ∀ u, Esh D ε μ u 0 s = gs (LK D (ord s) (bfs (s := s)) bsn ε μ u 0 Finset.univ) := fun u => by
      unfold Esh; rw [← gE_univ]; exact (LK_h (o := ord s) hD hR.e0.ne' μ u 0 Finset.univ).2
    rw [E1, E1]
    obtain ⟨v, hv, he⟩ := low_vec (LK_h (o := ord s) (fs := bfs (s := s)) (sn := bsn) hD hR.e0.ne' μ u1 0 Finset.univ).1
    have hf := fail_le hD (ord_inj s) (gr_ok hs) h1 Finset.univ hv he
    have ev1 : (ev v (LK D (ord s) (bfs (s := s)) bsn ε μ u1 0 Finset.univ)).re = gs (LK D (ord s) (bfs (s := s)) bsn ε μ u1 0 Finset.univ) := by
      unfold ev; rw [he, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
    have t := gs_le (LK D (ord s) (bfs (s := s)) bsn ε μ u2 0 Finset.univ) v hv
    have d : LK D (ord s) (bfs (s := s)) bsn ε μ u1 0 Finset.univ - LK D (ord s) (bfs (s := s)) bsn ε μ u2 0 Finset.univ = ∑ x, HI.emb x (Pm.fl 0 (u1 - u2)) := by
      unfold LK
      have : ∀ A B C B' : Matrix (s.V → Loc) (s.V → Loc) ℂ, A + B - C - (B' + B - C) = A - B' := fun A B C B' => by abel
      rw [this, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
      unfold osl; rw [emb_add, emb_add, fl_eq, fl_eq, fl_eq]; simp only [emb_add, emb_smul]; push_cast; module
    have d2 := congrArg (fun T => (ev v T).re) d; dsimp only at d2
    rw [ev_sub', Complex.sub_re, ev1, ev_sum', Complex.re_sum] at d2
    have l : ∑ x : s.V, -(4 * |u| * (cR D * ε^2)) ≤ ∑ x : s.V, (ev v (HI.emb x (Pm.fl 0 (u1 - u2)))).re := Finset.sum_le_sum fun x _ => by
      have a := fl_low hD 0 (u1 - u2) x v
      rw [abs_zero, mul_zero, zero_mul, zero_add, abs_sub_comm, hu] at a
      have := mul_le_mul_of_nonneg_left (hf x) (show 0 ≤ 4 * |u| by positivity); linarith
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, cS] at l
    linarith
  have a := key 0 u (by rw [sub_zero]) hR0; have b := key u 0 (by rw [zero_sub, abs_neg]) hR
  rw [pr0_E, pr0_E, show -(Esh D ε μ u 0 s / s.N) - -(Esh D ε μ 0 0 s / s.N) = (Esh D ε μ 0 0 s - Esh D ε μ u 0 s) / s.N by ring, abs_div, abs_of_pos N0, div_le_iff₀ N0, abs_le]
  constructor <;> linarith
end lay

/-! ## the spin field from (Z1) -/
lemma tail_sum {ι : Type} [Fintype ι] {w : ι → ℝ} {m : ι → ℤ} {a x : ℝ} (hw : ∀ i, 0 ≤ w i) (ha : 3 ≤ a) (hx : |x| + 1 ≤ a)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ i, w i * (if (k:ℝ)^2 ≤ (m i:ℝ)^2 then 1 else 0) ≤ 3 * Real.exp (-(a * k)) * ∑ i, w i) :
    1/2 * ∑ i, w i ≤ ∑ i, w i * Real.exp (x * m i) ∧ ∑ i, w i * Real.exp (x * m i) ≤ 4 * ∑ i, w i := by
  have W0 : 0 ≤ ∑ i, w i := Finset.sum_nonneg fun i _ => hw i
  constructor
  · have h1 := h 1 le_rfl
    have e : 3 * Real.exp (-(a * (1:ℕ))) ≤ 1/2 := by
      have a1 := Real.add_one_le_exp (1:ℝ)
      have a2 : (8:ℝ) ≤ Real.exp 3 := by
        calc (8:ℝ) = (1+1)^3 := by norm_num
          _ ≤ (Real.exp 1)^3 := pow_le_pow_left₀ (by norm_num) a1 3
          _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      have a3 : Real.exp (-(a * (1:ℕ))) ≤ 1/8 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num; exact a2.trans (Real.exp_le_exp.mpr ha)
      linarith
    have h2 := h1.trans (mul_le_mul_of_nonneg_right e W0)
    have h3 : ∑ i, w i - ∑ i, w i * (if ((1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 then 1 else 0) ≤ ∑ i, w i * Real.exp (x * m i) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_le_sum fun i _ => ?_
      by_cases hm : m i = 0
      · rw [hm]; norm_num
      · have : ((1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 := by exact_mod_cast (by have := Int.one_le_abs hm; rw [← sq_abs (m i)]; nlinarith : (1:ℤ)^2 ≤ (m i)^2)
        rw [if_pos this]; have := mul_nonneg (hw i) (Real.exp_pos (x * m i)).le; linarith
    have h4 := (sub_le_sub_left h2 (∑ i, w i)).trans h3; linarith
  · set M := ∑ i, (m i).natAbs with hM
    have pt : ∀ i, Real.exp (x * m i) ≤ 1 + ∑ k ∈ Finset.range M, Real.exp (|x| * (k+1:ℕ)) * (if ((k+1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 then 1 else 0) := fun i => by
      have nn : ∀ k ∈ Finset.range M, 0 ≤ Real.exp (|x| * (k+1:ℕ)) * (if ((k+1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 then (1:ℝ) else 0) := fun k _ => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> norm_num)
      by_cases hm : m i = 0
      · rw [hm]; have := Finset.sum_nonneg nn; rw [hm] at this; simpa using this
      · obtain ⟨k, hk⟩ : ∃ k, (m i).natAbs = k + 1 := ⟨(m i).natAbs - 1, by have := Int.natAbs_pos.mpr hm; omega⟩
        have kM : k ∈ Finset.range M := by
          have := Finset.single_le_sum (f := fun i => (m i).natAbs) (fun i _ => Nat.zero_le _) (Finset.mem_univ i)
          rw [Finset.mem_range]; have h' : (m i).natAbs ≤ M := this; omega
        have ab : |(m i:ℝ)| = ((k+1:ℕ):ℝ) := by rw [← hk, Nat.cast_natAbs, Int.cast_abs]
        have t := Finset.single_le_sum nn kM
        rw [if_pos (by rw [← ab, sq_abs]), mul_one] at t
        have : Real.exp (x * m i) ≤ Real.exp (|x| * (k+1:ℕ)) := Real.exp_le_exp.mpr (by rw [← ab, ← abs_mul]; exact le_abs_self _)
        linarith
    calc _ ≤ ∑ i, w i * (1 + ∑ k ∈ Finset.range M, Real.exp (|x| * (k+1:ℕ)) * (if ((k+1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 then 1 else 0)) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (pt i) (hw i)
      _ = ∑ i, w i + ∑ k ∈ Finset.range M, Real.exp (|x| * (k+1:ℕ)) * ∑ i, w i * (if ((k+1:ℕ):ℝ)^2 ≤ (m i:ℝ)^2 then 1 else 0) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, Finset.mul_sum]; rw [Finset.sum_comm]; congr 1
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, w i + ∑ k ∈ Finset.range M, 3 * (1/2:ℝ)^(k+1) * ∑ i, w i := by
          refine add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_)
          refine (mul_le_mul_of_nonneg_left (h (k+1) (by omega)) (Real.exp_pos _).le).trans ?_
          rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ W0
          have e1 : Real.exp (-1) ≤ 1/2 := by rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; have := Real.add_one_le_exp (1:ℝ); norm_num at this ⊢; linarith
          have : Real.exp (|x| * (k+1:ℕ)) * Real.exp (-(a * (k+1:ℕ))) ≤ (1/2:ℝ)^(k+1) := by
            rw [← Real.exp_add]; refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le e1 (k+1))
            rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
            have : (0:ℝ) ≤ ((k+1:ℕ):ℝ) := Nat.cast_nonneg _
            nlinarith
          linarith
      _ ≤ _ := by
          have g : ∀ M : ℕ, ∑ k ∈ Finset.range M, 3 * (1/2:ℝ)^(k+1) * ∑ i, w i = 3 * (1 - (1/2:ℝ)^M) * ∑ i, w i := fun M => by
            induction M with
            | zero => simp
            | succ M ih => rw [Finset.sum_range_succ, ih]; ring
          rw [g]; have : (0:ℝ) ≤ (1/2:ℝ)^M := by positivity
          nlinarith

section Zu
variable {D : Local}
/-- (Z1) bounds the effect of a spin field on the pressure -/
lemma up_Z1 (hD : D.Good) {ε μ u β us : ℝ} {n : ℕ} (h4 : 4 ≤ n+1) (hβ : 1 ≤ β) (h : FHG.Z1 (layP D ε (FHG.tor (n+1))) β μ us) (h3 : 3 ≤ us) (hu : |u| + 1 ≤ us) :
    |(layP D ε (FHG.tor (n+1))).pr β μ u 0 - (layP D ε (FHG.tor (n+1))).pr β μ 0 0| ≤ 3 * (β * Nn (n+1))⁻¹ := by
  set l := layP D ε (FHG.tor (n+1)) with hl
  have b0 : 0 < β := by linarith
  have N0 := Nn_pos (L := n+1)
  have eN : (FHG.tor (n+1)).N = Nn (n+1) := by unfold FHG.Shape.N Nn FHG.tor; push_cast; ring
  let sr : Fock (n+1) → ℝ := fun s => (HI.cnt nup s : ℝ) - HI.cnt ndn s
  let m : Fock (n+1) → ℤ := fun s => (HI.cnt nup s : ℤ) - HI.cnt ndn s
  have ms : ∀ s, ((m s : ℤ) : ℝ) = sr s := fun s => by simp only [m, sr]; push_cast; ring
  have K0 : cx (l.K μ 0 0) = Hmu D (n+1) ε μ := (cx_tor ε μ 0 n h4).trans (by rw [Complex.ofReal_zero, zero_smul, sub_zero])
  have Sc : cx l.S = (diagonal fun s : Fock (n+1) => (sr s : ℂ)) := cx_rpt (by unfold spS; exact RM.dg _)
  have Sr : l.S = (diagonal sr : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) := cx_inj (by rw [Sc]; ext i j; rw [cx_ap]; by_cases h : i = j <;> simp [h, diagonal_apply])
  have Ku : cx (l.K μ u 0) = Hmu D (n+1) ε μ - (u:ℂ) • diagonal fun s : Fock (n+1) => (sr s : ℂ) := by
    have : l.K μ u 0 = l.K μ 0 0 - u • l.S := by unfold FHG.Layer.K; simp only [zero_smul, sub_zero]
    rw [this, cx_sub, cx_smul, K0, Sc]
  have hH := Hmu_herm D (n+1) ε μ
  have hA : Herm ((-β) • Hmu D (n+1) ε μ) := by have := hH.rsmul (-β); rwa [show ((-β : ℝ):ℂ) • Hmu D (n+1) ε μ = (-β) • Hmu D (n+1) ε μ by ext i j; simp] at this
  have hc : Hmu D (n+1) ε μ * diagonal (fun s : Fock (n+1) => (sr s : ℂ)) = diagonal (fun s : Fock (n+1) => (sr s : ℂ)) * Hmu D (n+1) ε μ := (Hmu_cons hD (n+1) ε μ).commS
  set w : Fock (n+1) → ℝ := fun s => (E ((-β) • Hmu D (n+1) ε μ) s s).re with hw
  have w0 : ∀ s, 0 ≤ w s := E_dg_nn hA
  have hKu : Herm (Hmu D (n+1) ε μ - (u:ℂ) • diagonal fun s : Fock (n+1) => (sr s : ℂ)) := hH.sub ((herm_diag _).rsmul u)
  have tr : ∀ f : Fock (n+1) → ℝ, (HI.gexp β (Hmu D (n+1) ε μ - (u:ℂ) • diagonal fun s : Fock (n+1) => (sr s : ℂ)) * diagonal fun s => (f s : ℂ)).trace.re = ∑ s, w s * Real.exp (β * u * sr s) * f s := fun f => by
    rw [Pm.gexp_exp hKu]
    have e : (-β) • (Hmu D (n+1) ε μ - (u:ℂ) • diagonal fun s : Fock (n+1) => (sr s : ℂ)) = (-β) • Hmu D (n+1) ε μ + ((β * u : ℝ):ℂ) • diagonal fun s : Fock (n+1) => (sr s : ℂ) := by
      ext s t; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Complex.real_smul, smul_eq_mul]; push_cast; ring
    rw [e, tr_dg (by rw [smul_mul_assoc, mul_smul_comm, hc])]
  have tr0 : ∀ f : Fock (n+1) → ℝ, (HI.gexp β (Hmu D (n+1) ε μ) * diagonal fun s => (f s : ℂ)).trace.re = ∑ s, w s * f s := fun f => by
    have := tr_dg (A := (-β) • Hmu D (n+1) ε μ) (d := sr) (by rw [smul_mul_assoc, mul_smul_comm, hc]) 0 f
    rw [Complex.ofReal_zero, zero_smul, add_zero] at this
    rw [Pm.gexp_exp hH, this]; exact Finset.sum_congr rfl fun s _ => by rw [zero_mul, Real.exp_zero, mul_one]
  have one : (diagonal fun s : Fock (n+1) => ((1:ℝ) : ℂ)) = 1 := by rw [Complex.ofReal_one]; exact diagonal_one
  have p1 : pf β (cx (l.K μ u 0)) = ∑ s, w s * Real.exp (β * u * sr s) := by
    have := tr fun _ => 1; simp only [one, mul_one] at this; rw [Ku]; exact this
  have p0 : pf β (cx (l.K μ 0 0)) = ∑ s, w s := by
    have := tr0 fun _ => 1; simp only [one, mul_one] at this; rw [K0]; exact this
  have W0 : 0 < ∑ s, w s := by rw [← p0, K0]; haveI : Nonempty (Fock (n+1)) := ⟨fun _ _ => false⟩; exact pf_pos hH β
  have tail := tail_sum (w := w) (m := m) (a := β * us) (x := β * u) w0 (by nlinarith) (by rw [abs_mul, abs_of_pos b0]; nlinarith) (fun k hk => by
    let e : Fock (n+1) → ℝ := fun s => if (k:ℝ)^2 ≤ (m s:ℝ)^2 then 1 else 0
    have SS : l.S * l.S = (diagonal fun s => sr s * sr s : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) := by rw [Sr]; exact diagonal_mul_diagonal _ _
    have z := h k hk (diagonal e : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) (by
      rw [SS]
      refine ⟨diagonal_transpose _, ?_, ?_, fun ψ h1 h2 => ?_⟩
      · refine (diagonal_mul_diagonal _ _).trans ?_; congr 1; funext s; simp only [e]; split_ifs <;> norm_num
      · refine (diagonal_mul_diagonal _ _).trans (Eq.trans ?_ (diagonal_mul_diagonal _ _).symm); congr 1; funext s; ring
      · have h1' : ∀ s : Fock (n+1), e s * ψ s = ψ s := fun s => by have := congrFun h1 s; rwa [mulVec_diagonal] at this
        have h2' : ∑ s : Fock (n+1), ψ s * ψ s = 1 := h2
        show (k:ℝ)^2 ≤ ∑ s : Fock (n+1), ψ s * ((diagonal fun s => sr s * sr s : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) *ᵥ ψ) s
        rw [← mul_one ((k:ℝ)^2), ← h2', Finset.mul_sum]; refine Finset.sum_le_sum fun s _ => ?_
        rw [mulVec_diagonal]
        by_cases hs : (k:ℝ)^2 ≤ (m s:ℝ)^2
        · rw [ms] at hs; nlinarith [mul_self_nonneg (ψ s)]
        · have := h1' s; simp only [e, if_neg hs, zero_mul] at this; rw [← this]; simp)
    have hK := K_sym (D := D) ε (FHG.tor (n+1)) μ 0 0
    have g := gib_cx hK β (diagonal e : Matrix (Fock (n+1)) (Fock (n+1)) ℝ)
    have ce : cx (diagonal e : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) = diagonal fun s => (e s : ℂ) := by ext i j; rw [cx_ap]; by_cases h : i = j <;> simp [h, diagonal_apply]
    have g2 : FHG.gib β (l.K μ 0 0) (diagonal e : Matrix (Fock (n+1)) (Fock (n+1)) ℝ) * ∑ s, w s = ∑ s, w s * e s := by
      have := congrArg Complex.re g; rw [Complex.ofReal_re] at this
      refine (congrArg (· * ∑ s, w s) this.symm).trans ?_
      show (HI.gib β (cx (l.K μ 0 0)) (cx (diagonal e : Matrix (Fock (n+1)) (Fock (n+1)) ℝ))).re * _ = _
      rw [ce]; unfold HI.gib; rw [Complex.div_ofReal_re, p0, div_mul_cancel₀ _ W0.ne', K0]; exact tr0 e
    rw [← g2]; have := mul_le_mul_of_nonneg_right z W0.le
    rw [show β * us * (k:ℝ) = β * us * k from rfl]; exact this)
  simp only [ms] at tail
  rw [← p1, ← p0] at tail
  have P0 : 0 < pf β (cx (l.K μ 0 0)) := by rw [p0]; exact W0
  have hK := K_sym (D := D) ε (FHG.tor (n+1)) μ 0 0; have hK' := K_sym (D := D) ε (FHG.tor (n+1)) μ u 0
  have e : l.pr β μ u 0 - l.pr β μ 0 0 = (Real.log (pf β (cx (l.K μ u 0))) - Real.log (pf β (cx (l.K μ 0 0)))) * (β * Nn (n+1))⁻¹ := by
    unfold FHG.Layer.pr; rw [trE_pf hK, trE_pf hK', eN]; ring
  have P1 : 0 < pf β (cx (l.K μ u 0)) := by linarith [tail.1]
  rw [e, abs_mul, abs_of_nonneg (show 0 ≤ (β * Nn (n+1))⁻¹ by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [← Real.log_div P1.ne' P0.ne', abs_le]
  have q0 : 0 < pf β (cx (l.K μ u 0)) / pf β (cx (l.K μ 0 0)) := div_pos P1 P0
  have q1 : 1/2 ≤ pf β (cx (l.K μ u 0)) / pf β (cx (l.K μ 0 0)) := by rw [le_div_iff₀ P0]; exact tail.1
  have q2 : pf β (cx (l.K μ u 0)) / pf β (cx (l.K μ 0 0)) ≤ 4 := by rw [div_le_iff₀ P0]; exact tail.2
  constructor
  · have := Real.one_sub_inv_le_log_of_pos q0
    have i : (pf β (cx (l.K μ u 0)) / pf β (cx (l.K μ 0 0)))⁻¹ ≤ 2 := by rw [inv_le_comm₀ q0 (by norm_num)]; linarith
    linarith
  · have := Real.log_le_sub_one_of_pos q0; linarith
end Zu

/-! ## trial vectors -/
/-- a fully successful vector has the energy of the pure model up to `Cε` for each site -/
theorem lft_en {D : Local} (hD : D.Good) : ∃ C > 0, ∃ e1 > 0, ∀ ε, 0 < ε → ε ≤ e1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ : ℝ, ∀ φ : Vec (Spin L), ‖φ‖ = 1 →
    (ev (lft D φ) (Hmu D L ε μ)).re ≤ (ev φ (Hm L μ)).re + C * ε * Nn L := by
  obtain ⟨C1, e1, hC1, he1, hI⟩ := I_1z_proof hD
  refine ⟨C1 + 1, by positivity, e1/2, by positivity, fun ε h0 h1 L nz hev hL4 μ φ hφ => ?_⟩
  have hN := Nn_pos (L := L)
  obtain ⟨a, nD, nV, X, DX, X', VX, e, pa, pD, pV, bD, bV⟩ := hI ε h0 (by linarith) L nz hev hL4 μ
  have hcard : ((Finset.univ : Finset (HI.Site L)).card : ℝ) = Nn L := by
    rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; unfold Nn; push_cast; ring
  have sV : ∑ i, opN (VX i) ≤ Nn L * (C1 * ε) := by
    calc _ ≤ ∑ i, ∑ x : HI.Site L, (if x ∈ X' i then ((X' i).card:ℝ)^2 * opN (VX i) else 0) := Finset.sum_le_sum fun i _ => by
          rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul]
          have h1 : (1:ℝ) ≤ (X' i).card := by exact_mod_cast Finset.card_pos.mpr (pV i).2.2.2
          have h2 : (1:ℝ) ≤ (X' i).card * ((X' i).card:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg ((X' i).card:ℝ))]
          rw [← mul_assoc]; exact le_mul_of_one_le_left (opN_nonneg _) h2
      _ = ∑ x : HI.Site L, ∑ i, (if x ∈ X' i then ((X' i).card:ℝ)^2 * opN (VX i) else 0) := Finset.sum_comm
      _ ≤ ∑ x : HI.Site L, C1 * ε := Finset.sum_le_sum fun x _ => bV x
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have n1 : ‖lft D φ‖ = 1 := by rw [lft_norm hD, hφ]
  have za : ∀ x, (ev (lft D φ) (a x)).re = 0 := by
    intro x; rw [(pa x).2.2.2.1]; unfold ev; rw [act_mul, lft_q0 hD, act_zero, inner_zero_right]; rfl
  have zD : ∀ i, (ev (lft D φ) (DX i)).re = 0 := by
    intro i; rw [(pD i).2.2.2]; unfold ev; rw [act_mul, lft_Q0 hD, act_zero, inner_zero_right]; rfl
  have bV' : ∑ i, (ev (lft D φ) (VX i)).re ≤ Nn L * (C1 * ε) := (Finset.sum_le_sum fun i _ => by
    have := (le_abs_self _).trans (re_ev_le (lft D φ) (VX i)); rwa [n1, one_pow, mul_one] at this).trans sV
  have : (ev (lft D φ) (Hmu D L ε μ)).re = (ev φ (Hm L μ)).re + ∑ i, (ev (lft D φ) (VX i)).re := by
    unfold Hm
    have q := congrArg (fun T => ex (vst (lft D φ)) T) e
    simp only [ex_add', ex_sub', ex_smul', ex_sum', ex_vstv] at q
    rw [q, ev_sub', ev_smul, lft_Exch hD, lft_Qop hD]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_sum, Complex.re_ofReal_mul, za, zD, Finset.sum_const_zero, add_zero, zero_add]
    simp
  rw [this]; have := mul_nonneg h0.le hN.le; nlinarith

section pg
variable {n : Type} [Fintype n] [DecidableEq n]
lemma ev_z (z : ℝ) (v : Vec n) (A : Matrix n n ℂ) : ev ((z:ℂ) • v) A = ((z^2 : ℝ):ℂ) * ev v A := by
  unfold ev; rw [act_vsmul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast; ring
lemma orth_ch {Q : Matrix n n ℂ} (hQ : Herm Q) {v w : Vec n} {a b : ℝ} (h1 : act Q v = (a:ℂ) • v) (h2 : act Q w = (b:ℂ) • w) (h : a ≠ b) : (Inner.inner ℂ v w : ℂ) = 0 := by
  have e : (Inner.inner ℂ (act Q v) w : ℂ) = Inner.inner ℂ v (act Q w) := by rw [inner_act_left, show Qᴴ = Q from hQ]
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at e
  have : ((a - b : ℝ):ℂ) * Inner.inner ℂ v w = 0 := by push_cast; rw [sub_mul, e, sub_self]
  exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast sub_ne_zero.mpr h)
/-- **pin gain**: an eigenvector with order and a small double commutator gives a trial vector with a mean of `B` -/
theorem pinGain {K B Q : Matrix n n ℂ} (hK : Herm K) (hQ : Herm Q) (hQB : Q * B = B * Q - B) (oB : opN B ≤ 1) {w : Vec n} {En k m0 δ : ℝ} (h1 : ‖w‖ = 1) (hE : act K w = (En:ℂ) • w)
    (hk : act Q w = (k:ℂ) • w) (hm : 0 < m0) (hP : m0 ≤ (ev w (Bᴴ * B)).re) (hd0 : 0 ≤ δ) (hd : (ev w (brk Bᴴ (brk K B))).re ≤ δ) :
    ∃ φ : Vec n, ‖φ‖ = 1 ∧ (ev φ K).re ≤ En + (δ + (En - gs K)) / (2 * m0) ∧ Real.sqrt m0 ≤ 2 * (ev φ B).re := by
  set b := act B w with hb
  have nb : ‖b‖^2 = (ev w (Bᴴ * B)).re := (ev_self w B).symm
  have b2 : m0 ≤ ‖b‖^2 := by rw [nb]; exact hP
  have b0 : 0 < ‖b‖ := by by_contra h; have : ‖b‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _); rw [this] at b2; norm_num at b2; linarith
  have dn : ∀ (v : Vec n) (a : ℝ), act Q v = (a:ℂ) • v → act Q (act B v) = ((a - 1 : ℝ):ℂ) • act B v := fun v a h => by
    rw [← act_mul, hQB, act_sub, act_mul, h, act_vsmul]; push_cast; rw [sub_smul, one_smul]
  have qb := dn w k hk
  have qbb := dn _ _ qb
  have ee : (ev w (Bᴴ * K * B)).re = (ev b K).re := by unfold ev; rw [mul_assoc, act_mul, ← inner_act_left, act_mul]
  have ee' : (ev w (B * K * Bᴴ)).re = (ev (act Bᴴ w) K).re := by unfold ev; rw [mul_assoc, act_mul, inner_act_left, conjTranspose_conjTranspose, act_mul]
  have r1 : (ev w (Bᴴ * B * K)).re = En * ‖b‖^2 := by unfold ev; rw [act_mul, hE, act_vsmul, inner_smul_right, Complex.re_ofReal_mul, nb]; rfl
  have r2 : (ev w (K * (B * Bᴴ))).re = En * ‖act Bᴴ w‖^2 := by
    have := ev_self w Bᴴ; rw [conjTranspose_conjTranspose] at this
    rw [← this]; unfold ev; rw [act_mul, ← show Kᴴ = K from hK, ← inner_act_left, hE, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  have key : (ev w (brk Bᴴ (brk K B))).re = (ev b K).re + (ev (act Bᴴ w) K).re - En * (‖b‖^2 + ‖act Bᴴ w‖^2) := by
    have : brk Bᴴ (brk K B) = Bᴴ * K * B - Bᴴ * B * K - (K * (B * Bᴴ) - B * K * Bᴴ) := by unfold brk; noncomm_ring
    rw [this, ev_sub', ev_sub', ev_sub']; simp only [Complex.sub_re]; rw [ee, ee', r1, r2]; ring
  have low := form_ge_gs K (act Bᴴ w)
  have nbs : ‖act Bᴴ w‖^2 ≤ 1 := by
    have := (norm_act_le Bᴴ w).trans (mul_le_mul_of_nonneg_right ((opN_star_le _).trans oB) (norm_nonneg _)); rw [h1, one_mul] at this
    exact pow_le_one₀ (norm_nonneg _) this
  have eg : gs K ≤ En := by have := gs_le K w h1; unfold ev at this; rw [hE, inner_smul_right, inner_self_eq_norm_sq_to_K, h1] at this; simpa using this
  have up : (ev b K).re ≤ δ + (En - gs K) + En * ‖b‖^2 := by nlinarith
  have o1 : (Inner.inner ℂ w b : ℂ) = 0 := orth_ch hQ hk qb (by linarith)
  have o2 : (Inner.inner ℂ w (act B b) : ℂ) = 0 := orth_ch hQ hk qbb (by linarith)
  have o3 : (Inner.inner ℂ b (act B b) : ℂ) = 0 := orth_ch hQ qb qbb (by linarith)
  have o1' : (Inner.inner ℂ b w : ℂ) = 0 := by rw [← inner_conj_symm, o1, map_zero]
  set t : ℝ := ‖b‖⁻¹ with ht
  have t0 : 0 < t := inv_pos.mpr b0
  have tb : t * ‖b‖ = 1 := inv_mul_cancel₀ b0.ne'
  set ψ : Vec n := w + (t:ℂ) • b with hψ
  have nψ : ‖ψ‖^2 = 2 := by
    have : ((‖ψ‖^2 : ℝ):ℂ) = Inner.inner ℂ ψ ψ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have e : (Inner.inner ℂ ψ ψ : ℂ) = ((‖w‖^2 + (t * ‖b‖)^2 : ℝ):ℂ) := by
      rw [hψ, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, o1, o1', inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      push_cast; simp; ring
    rw [e, tb, h1] at this; have := Complex.ofReal_injective this; rw [this]; norm_num
  set r : ℝ := (Real.sqrt 2)⁻¹ with hr
  have r2' : r^2 = 1/2 := by rw [hr, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have r0 : 0 < r := by positivity
  refine ⟨(r:ℂ) • ψ, ?_, ?_, ?_⟩
  · have : ‖(r:ℂ) • ψ‖^2 = 1 := by rw [norm_smul, mul_pow, nψ, Complex.norm_real, Real.norm_of_nonneg r0.le, r2']; norm_num
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp this
  · have eK : (ev ψ K).re = En + t^2 * (ev b K).re := by
      have c1 : (Inner.inner ℂ w (act K b) : ℂ) = 0 := by rw [← show Kᴴ = K from hK, ← inner_act_left, hE, inner_smul_left, o1, mul_zero]
      unfold ev; rw [hψ, act_vadd, act_vsmul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, c1, hE, inner_smul_right, inner_smul_right, o1', inner_self_eq_norm_sq_to_K, h1, Complex.conj_ofReal]
      have : (t:ℂ) * ((t:ℂ) * Inner.inner ℂ b (act K b)) = ((t^2:ℝ):ℂ) * Inner.inner ℂ b (act K b) := by push_cast; ring
      rw [this]; simp only [Complex.add_re, Complex.re_ofReal_mul, mul_zero, add_zero, zero_add]; simp
    rw [ev_z, Complex.re_ofReal_mul, r2', eK]
    have t2 : t^2 * ‖b‖^2 = 1 := by rw [← mul_pow, tb, one_pow]
    have a1 := mul_le_mul_of_nonneg_left up (sq_nonneg t)
    have a2 : t^2 * m0 ≤ 1 := by rw [← t2]; exact mul_le_mul_of_nonneg_left b2 (sq_nonneg t)
    have a3 : t^2 * (δ + (En - gs K)) ≤ (δ + (En - gs K)) / m0 := by rw [le_div_iff₀ hm]; nlinarith
    have a4 : (δ + (En - gs K)) / (2 * m0) = (δ + (En - gs K)) / m0 / 2 := by rw [mul_comm, div_div]
    have a5 : t^2 * (δ + (En - gs K) + En * ‖b‖^2) = t^2 * (δ + (En - gs K)) + En := by rw [mul_add]; have : t^2 * (En * ‖b‖^2) = En * (t^2 * ‖b‖^2) := by ring
                                                                                        rw [this, t2, mul_one]
    rw [a4]; linarith
  · have eB : (ev ψ B).re = ‖b‖ := by
      unfold ev; rw [hψ, act_vadd, act_vsmul, ← hb, inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, o1, o2, o3, inner_self_eq_norm_sq_to_K, Complex.conj_ofReal]
      have : (t:ℂ) * (‖b‖:ℂ)^2 = ((t * ‖b‖ * ‖b‖ : ℝ):ℂ) := by push_cast; ring
      simp only [mul_zero, add_zero, zero_add]; erw [this]; rw [tb, one_mul, Complex.ofReal_re]
    rw [ev_z, Complex.re_ofReal_mul, r2', eB]
    have : Real.sqrt m0 ≤ ‖b‖ := by rw [← Real.sqrt_sq (norm_nonneg b)]; exact Real.sqrt_le_sqrt b2
    linarith
end pg
end FH.HX.U
#print axioms FH.HX.U.up_small
#print axioms FH.HX.U.up_Z1
#print axioms FH.HX.U.lft_en
#print axioms FH.HX.U.pinGain
