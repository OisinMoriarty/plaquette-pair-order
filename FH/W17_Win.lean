/-
W17_Win. First and second coefficients of the exact jet `zex` for windows (bins) of a circle of length β, as Gibbs
expectation and time ordered rectangle of `D84P`. Pure operator calculus on ordered traces, no path expansion.
Conventions: the two orders in time give the same value for one Hermitian direction (|u-v|); the diagonal u = v has
measure zero and the kernel is continuous there; a duo is the FULL square, without 1/2; the unit of cell time
is D.τ, so first order has the factor D.τ and second order D.τ²; the jet is not divided by the partition function.
-/
import FH.V84S_Exact
import FH.D84P_Exact
import FH.C86Q_NeedA
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W17
open Classical FH.V84T FH.V84Z FH.V84J FH.V84S FH.W13 FH.W13.Slot FH.C86Z FH.HR

section gen
variable {n : Type} [Fintype n] [DecidableEq n] {Y F : Matrix n n ℂ} {β : ℝ}

theorem gexp_h (hY : Herm Y) (s : ℝ) : (gexp s Y)ᴴ = gexp s Y := by
  unfold gexp; rw [fcal_star hY]; congr 1; funext x; exact Complex.conj_ofReal _

/-- a trace equal to its conjugate is real -/
theorem tr_real {A : Matrix n n ℂ} (h : Aᴴ.trace = A.trace) : A.trace = (A.trace.re : ℂ) := by
  rw [trace_conjTranspose] at h
  exact (Complex.conj_eq_iff_re.1 h).symm

theorem one_real (hY : Herm Y) (hF : Herm F) : (gexp β Y * F).trace = ((gexp β Y * F).trace.re : ℂ) := by
  refine tr_real ?_
  rw [conjTranspose_mul, gexp_h hY, show Fᴴ = F from hF, trace_mul_comm]

/-- the first coefficient in physical form -/
theorem one_gib [Nonempty n] (hY : Herm Y) (hF : Herm F) : (gexp β Y * F).trace = ((pf β Y * (HI.gib β Y F).re : ℝ) : ℂ) := by
  rw [one_real hY hF]
  congr 1
  unfold HI.gib
  rw [Complex.div_ofReal_re, mul_div_cancel₀ _ (pf_pos hY β).ne']

theorem corr_heat [Nonempty n] (hY : Herm Y) (hF : Herm F) (u : ℝ) : V84J.corr β Y F F u = ((pf β Y * D84P.heat β Y F u : ℝ) : ℂ) := by
  have e : V84J.corr β Y F F u = (gexp (β-u) Y * F * gexp u Y * F).trace := by
    unfold V84J.corr hz
    rw [show β - u = β + -u by ring, ← V84T.gexp_add hY]
    simp only [Matrix.mul_assoc]
  have r : (gexp (β-u) Y * F * gexp u Y * F).trace = ((gexp (β-u) Y * F * gexp u Y * F).trace.re : ℂ) := by
    refine tr_real ?_
    simp only [conjTranspose_mul, gexp_h hY, show Fᴴ = F from hF]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [e, r]
  congr 1
  unfold D84P.heat
  rw [mul_div_cancel₀ _ (pf_pos hY β).ne']

/-- both orders in time and the diagonal -/
theorem pairv_heat [Nonempty n] (hY : Herm Y) (hF : Herm F) (s t : ℝ) :
    pairv β Y F F s t = ((pf β Y * D84P.heat β Y F |s-t| : ℝ) : ℂ) := by
  rw [← corr_heat hY hF]
  rcases lt_trichotomy t s with h | h | h
  · rw [pairv_gt hY β F F h, abs_of_pos (sub_pos.2 h)]
  · subst h
    have k := tr_shift hY β t [(F,0),(F,0)]
    simp only [List.map_cons, List.map_nil, zero_add, V84T.tr, prodz, List.prod_cons, List.prod_nil, mul_one, V84T.hz_zero hY] at k
    unfold pairv V84J.corr
    rw [if_neg (lt_irrefl _), sub_self, abs_zero, V84T.hz_zero hY]
    exact k
  · have w : pairv β Y F F s t = pairv β Y F F t s := by
      unfold pairv; rw [if_neg (not_lt.2 h.le), if_pos h]
    rw [w, pairv_gt hY β F F h, abs_sub_comm, abs_of_pos (sub_pos.2 h)]

theorem pairv_sum {ι : Type} [Fintype ι] (O : ι → Matrix n n ℂ) (w : ι → ℝ) (s t : ℝ) :
    ∑ i, ∑ j, (w i * w j : ℂ) * pairv β Y (O i) (O j) s t = pairv β Y (D84P.weighted O w) (D84P.weighted O w) s t := by
  have z (r : ℝ) : hz Y (D84P.weighted O w) r = ∑ i, (w i : ℂ) • hz Y (O i) r := hz_sum _ _ _ _
  unfold pairv
  split
  · simp only [z, Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    first
    | (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring1)
    | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring1)
  · simp only [z, Finset.sum_mul, Finset.mul_sum, trace_sum, smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul]
    first
    | (refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring1)
    | (rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_; ring1)

/-! ### one and two events in the jet -/

theorem lord_one (hY : Herm Y) (A : Matrix n n ℂ) (t : ℝ) : lord β Y ![A,1,1,1] ![t,0,0,0] = (gexp β Y * A).trace := by
  rw [lord_moves hY β _ (t' := fun _ => t) (by intro i; fin_cases i <;> simp),
    lord_eq β Y _ (1 : Equiv.Perm (Fin 4)) (fun i j h => key_lt.mpr (Or.inr ⟨rfl, h⟩))]
  have h2 := tr_shift hY β t [(A,0),((1 : Matrix n n ℂ),0),(1,0),(1,0)]
  simp only [List.map_cons, List.map_nil, zero_add] at h2
  unfold word
  have e : (List.ofFn fun i : Fin 4 => ((![A,1,1,1] : Fin 4 → Matrix n n ℂ) ((1 : Equiv.Perm (Fin 4)) i), t)) =
      [(A,t),(1,t),(1,t),(1,t)] := by simp [List.ofFn_succ]
  rw [e, h2]
  simp [V84T.tr, prodz, V84T.hz_zero hY]

theorem lord_two (hY : Herm Y) (A B : Matrix n n ℂ) {s t : ℝ} (h : s ≠ t) : lord β Y ![A,B,1,1] ![s,t,0,0] = pairv β Y A B s t := by
  rcases lt_or_gt_of_ne h with l | l
  · rw [lord_moves hY β _ (t' := ![s,t,s,s]) (by intro i; fin_cases i <;> simp),
      lord_eq β Y _ (Equiv.swap 0 1) (by
        intro i j hij
        refine key_lt.mpr ?_
        fin_cases i <;> fin_cases j <;> simp_all [Equiv.swap_apply_def])]
    unfold word pairv
    rw [if_neg (not_lt.2 l.le)]
    simp [List.ofFn_succ, V84T.tr, prodz, V84Z.hz_one hY, Equiv.swap_apply_def]
  · rw [lord_moves hY β _ (t' := ![s,t,t,t]) (by intro i; fin_cases i <;> simp),
      lord_eq β Y _ (1 : Equiv.Perm (Fin 4)) (by
        intro i j hij
        refine key_lt.mpr ?_
        fin_cases i <;> fin_cases j <;> simp_all)]
    unfold word pairv
    rw [if_pos l]
    simp [List.ofFn_succ, V84T.tr, prodz, V84Z.hz_one hY]

theorem proj2 (β : ℝ) : ((leb β).prod ((leb β).prod ((Measure.dirac (0:ℝ)).prod (Measure.dirac (0:ℝ))))).map (Prod.map id Prod.fst) = (leb β).prod (leb β) := by
  have e1 : ((leb β).prod ((Measure.dirac (0:ℝ)).prod (Measure.dirac (0:ℝ)))).map Prod.fst = leb β := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  rw [← Measure.map_prod_map _ _ measurable_id measurable_fst, Measure.map_id, e1]

theorem slip2 (β : ℝ) {F : ℝ × ℝ → ℂ} (hF : Integrable F ((leb β).prod (leb β))) :
    ∫ r : R4, F (r.1, r.2.1) ∂(leb β).prod ((leb β).prod ((Measure.dirac 0).prod (Measure.dirac 0))) = ∫ p, F p ∂(leb β).prod (leb β) := by
  rw [← proj2] at hF ⊢
  exact (integral_map (measurable_id.prodMap measurable_fst).aemeasurable hF.aestronglyMeasurable).symm

variable {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {Z : Src n T X E}

/-- first coefficient of the exact jet -/
theorem zex_one (hZ : Z.Ok) (e : E) :
    zex Z ![some (.inr e),none,none,none] = ∫ t, (gexp Z.β Z.Y * Z.O t e).trace ∂leb Z.β := by
  have h (r : R4) : lord Z.β Z.Y (fun i => Z.op ((![some (.inr e),none,none,none] : Slot (Coord T X E)) i) (V84Z.quad ℝ r i))
      (fun i => Z.tm ((![some (.inr e),none,none,none] : Slot (Coord T X E)) i) (V84Z.quad ℝ r i)) = (gexp Z.β Z.Y * Z.O r.1 e).trace := by
    rw [← lord_one hZ.herm (Z.O r.1 e) r.1]
    congr 1 <;> funext i <;> fin_cases i <;> rfl
  unfold zex
  simp only [h]
  refine (integral_fun_fst (μ := leb Z.β) (ν := (Measure.dirac (0:ℝ)).prod ((Measure.dirac (0:ℝ)).prod (Measure.dirac (0:ℝ))))
    fun t => (gexp Z.β Z.Y * Z.O t e).trace).trans ?_
  simp [Measure.real]

theorem off_diag (β : ℝ) : ∀ᵐ p ∂(leb β).prod (leb β), p.1 ≠ p.2 := by
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : ℝ × ℝ => p.1 ≠ p.2)
    ((measurableSet_eq_fun measurable_fst measurable_snd).compl)).mpr ?_
  exact ae_of_all _ fun t => ae_restrict_of_ae (by
    have : ∀ᵐ s : ℝ, s ≠ t := by simp [ae_iff, measure_singleton]
    exact this.mono fun s h => h.symm)

/-- second coefficient of the exact jet, both orders in time -/
theorem zex_two (hZ : Z.Ok) (e e' : E) (hi : Integrable (fun p : ℝ × ℝ => pairv Z.β Z.Y (Z.O p.1 e) (Z.O p.2 e') p.1 p.2) ((leb Z.β).prod (leb Z.β))) :
    zex Z ![some (.inr e),some (.inr e'),none,none] =
      ∫ p : ℝ × ℝ, pairv Z.β Z.Y (Z.O p.1 e) (Z.O p.2 e') p.1 p.2 ∂(leb Z.β).prod (leb Z.β) := by
  rw [← slip2 _ hi]
  have q : ∀ᵐ r : R4 ∂(leb Z.β).prod ((leb Z.β).prod ((Measure.dirac 0).prod (Measure.dirac 0))), r.1 ≠ r.2.1 := by
    have o := off_diag Z.β
    rw [← proj2] at o
    exact ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable o
  unfold zex
  refine integral_congr_ae ?_
  filter_upwards [q] with r hr
  rw [← lord_two hZ.herm _ _ hr]
  congr 1 <;> funext i <;> fin_cases i <;> rfl
end gen

/-! ### windows of the cell k -/
section win
variable {D : Local} {ε μ : ℝ} {d J : ℕ} [NeZero d] [NeZero J]
open FH.PA FH.Q84.Need FH.C86Q

/-- the bins of a partition of the cell k -/
def wbin (k : ℕ) (x : ℕ → ℝ) (n : ℕ) (m : Fin n) : Set ℝ := Set.Ioc ((k:ℝ) + x m) (k + x (m+1))

theorem part_mono {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : x i ≤ x j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (h.mono j (by omega))

theorem wbins {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) : Bins J n (wbin k x n) where
  meas _ := measurableSet_Ioc
  disj i j hij := by
    refine Set.disjoint_left.2 fun t a b => ?_
    unfold wbin at a b
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with l | l
    · have := part_mono h (show i.val+1 ≤ j.val from l) (by omega); linarith [a.2, b.1]
    · have := part_mono h (show j.val+1 ≤ i.val from l) (by omega); linarith [b.2, a.1]
  sub i t a := by
    have h0 := part_mono h (Nat.zero_le i.val) (by omega)
    have h1 := part_mono h (show i.val+1 ≤ n by omega) le_rfl
    rw [h.z] at h0; rw [h.o] at h1
    have kj : (k:ℝ) + 1 ≤ J := by exact_mod_cast hk
    have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
    exact ⟨by linarith [a.1], by linarith [a.2]⟩

/-- a bin in physical time -/
def pbin (D : Local) (k : ℕ) (x : ℕ → ℝ) (m : ℕ) : Set ℝ := Set.Ioc (D.τ * x m + D.τ * k) (D.τ * x (m+1) + D.τ * k)

theorem mem_pbin (hD : D.Good) (k : ℕ) (x : ℕ → ℝ) {n : ℕ} (m : Fin n) (t : ℝ) : t / D.τ ∈ wbin k x n m ↔ t ∈ pbin D k x m := by
  unfold wbin pbin
  rw [Set.mem_Ioc, Set.mem_Ioc, lt_div_iff₀ hD.τpos, div_le_iff₀ hD.τpos]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem pbin_sub (hD : D.Good) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (m : Fin n) :
    pbin D k x m ⊆ Set.Ioc 0 (D.τ * J) := fun t ht => by
  have q := (wbins (J := J) h hk).sub m ((mem_pbin hD k x m t).2 ht)
  exact ⟨(div_pos_iff_of_pos_right hD.τpos).1 q.1, by have := (div_le_iff₀ hD.τpos).1 q.2; linarith⟩

/-- integral over a bin in the coordinate of the cell -/
theorem bin_int (hD : D.Good) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (m : Fin n) (f : ℝ → ℂ) :
    ∫ t, (pbin D k x m).indicator f t ∂leb (D.τ * J) = (D.τ : ℂ) * ∫ u in x m..x (m+1), f (D.τ * u + D.τ * k) := by
  have hm : MeasurableSet (pbin D k x m) := measurableSet_Ioc
  rw [integral_indicator hm]
  unfold leb
  rw [Measure.restrict_restrict hm, Set.inter_eq_left.2 (pbin_sub hD h hk m), intervalIntegral.integral_comp_mul_add _ hD.τpos.ne',
    intervalIntegral.integral_of_le (by have := h.mono m m.2; have := hD.τpos; nlinarith), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hD.τpos.ne', Complex.ofReal_one, one_mul]
  rfl

/-- exact jet of one constant operator family in the windows of the cell k -/
def zw (D : Local) (ε μ : ℝ) (d J : ℕ) [NeZero d] (Op : HI.Link d → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) (k n : ℕ) (x : ℕ → ℝ) :
    Jet (Coord Empty (Pl d) (Fin n × HI.Link d)) := zex (model D ε μ d J (fun t : Empty => t.elim) (cutM d (fun _ => Op) D (wbin k x n)))

variable (Op : HI.Link d → Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ)

theorem zw_ok (hD : D.Good) (k n : ℕ) (x : ℕ → ℝ) : (model D ε μ d J (fun t : Empty => t.elim) (cutM d (fun _ => Op) D (wbin k x n))).Ok := by
  refine model_ok hD (fun t => t.elim) fun e i j => ⟨?_, ‖Op e.2 i j‖, fun r => ?_⟩
  · have : (fun r => cutM d (fun _ => Op) D (wbin k x n) r e i j) = fun r => if r / D.τ ∈ wbin k x n e.1 then Op e.2 i j else 0 := by
      funext r; unfold cutM; split <;> rfl
    rw [this]
    exact Measurable.ite ((measurable_id.div_const _) measurableSet_Ioc) measurable_const measurable_const
  · unfold cutM; split
    · exact le_rfl
    · simp

theorem cut_at (hD : D.Good) (k n : ℕ) (x : ℕ → ℝ) (m : Fin n) (i : HI.Link d) (t : ℝ) :
    cutM d (fun _ => Op) D (wbin k x n) t (m,i) = if t ∈ pbin D k x m then Op i else 0 := by
  unfold cutM; exact if_congr (mem_pbin hD k x m t) rfl rfl

variable {Op}

theorem zw_one (hD : D.Good) (hO : ∀ i, Herm (Op i)) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (m : Fin n) (i : HI.Link d) :
    zw D ε μ d J Op k n x (C86Q.one (m,i)) =
      (((x (m+1) - x m) * (D.τ * (pf (D.τ*J) (two (Hmu D d ε μ)) * (HI.gib (D.τ*J) (two (Hmu D d ε μ)) (Op i)).re)) : ℝ) : ℂ) := by
  have hY := two_herm (Hmu_herm D d ε μ)
  have e : (C86Q.one (m,i) : Slot (Coord Empty (Pl d) (Fin n × HI.Link d))) = ![some (.inr (m,i)),none,none,none] := by
    funext j; fin_cases j <;> rfl
  rw [e]
  refine (zex_one (zw_ok Op hD k n x) (m,i)).trans ?_
  change ∫ t, (gexp (D.τ*J) (two (Hmu D d ε μ)) * cutM d (fun _ => Op) D (wbin k x n) t (m,i)).trace ∂leb (D.τ*J) = _
  have c : (fun t => (gexp (D.τ*J) (two (Hmu D d ε μ)) * cutM d (fun _ => Op) D (wbin k x n) t (m,i)).trace) =
      (pbin D k x m).indicator fun _ => (gexp (D.τ*J) (two (Hmu D d ε μ)) * Op i).trace := by
    funext t
    rw [cut_at Op hD, Set.indicator_apply]
    split_ifs <;> simp
  rw [c, bin_int hD h hk, intervalIntegral.integral_const, one_gib hY (hO i), Complex.real_smul]
  push_cast; ring

/-- **first order**: the sum over the bins is D.τ times the trace -/
theorem zw_one_sum (hD : D.Good) (hO : ∀ i, Herm (Op i)) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (i : HI.Link d) :
    ∑ m, zw D ε μ d J Op k n x (C86Q.one (m,i)) =
      ((D.τ * (pf (D.τ*J) (two (Hmu D d ε μ)) * (HI.gib (D.τ*J) (two (Hmu D d ε μ)) (Op i)).re) : ℝ) : ℂ) := by
  simp only [zw_one hD hO h hk]
  rw [← Complex.ofReal_sum, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun m => x (m+1) - x m), Finset.sum_range_sub, h.z, h.o, sub_zero, one_mul]

theorem ind_two (A : Set ℝ) (f : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : (A ×ˢ A).indicator f p = A.indicator (fun s => A.indicator (fun t => f (s,t)) p.2) p.1 := by
  simp only [Set.indicator_apply, Set.mem_prod]
  split_ifs <;> simp_all

/-- **second order**, one bin and one real direction w -/
theorem zw_two (hD : D.Good) (hO : ∀ i, Herm (Op i)) {n : ℕ} {x : ℕ → ℝ} {δ : ℝ} (h : HR.Path.Part n x δ) {k : ℕ} (hk : k < J) (w : HI.Link d → ℝ) (m : Fin n) :
    ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * zw D ε μ d J Op k n x (C86Q.duo (m,i) (m,j)) =
      ((pf (D.τ*J) (two (Hmu D d ε μ)) * (D.τ^2 * D84P.rectangle (D.τ*J) D.τ (two (Hmu D d ε μ)) (D84P.weighted Op w) (x m) (x (m+1))) : ℝ) : ℂ) := by
  have hY := two_herm (Hmu_herm D d ε μ)
  set Y := two (Hmu D d ε μ) with hYd
  set β := D.τ*J with hβ
  set A := pbin D k x m with hA
  have mA : MeasurableSet A := measurableSet_Ioc
  have bd (F G : Matrix (Fock d × Fock d) (Fock d × Fock d) ℂ) : Integrable (fun p : ℝ × ℝ => pairv β Y F G p.1 p.2) ((leb β).prod (leb β)) := by
    obtain ⟨B, hB⟩ := corr_bound hY (β := β) F G
    have mem : ∀ᵐ t ∂leb β, t ∈ Set.Ioc 0 β := ae_restrict_mem measurableSet_Ioc
    exact Integrable.of_bound (C := B) (pairv_meas hY _ _ _).aestronglyMeasurable (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae mem, Measure.quasiMeasurePreserving_snd.ae mem] with p h1 h2
      exact hB _ _ h1 h2)
  have ptw (i j : HI.Link d) : (fun p : ℝ × ℝ => pairv β Y (cutM d (fun _ => Op) D (wbin k x n) p.1 (m,i)) (cutM d (fun _ => Op) D (wbin k x n) p.2 (m,j)) p.1 p.2) =
      (A ×ˢ A).indicator fun p => pairv β Y (Op i) (Op j) p.1 p.2 := by
    funext p
    rw [cut_at Op hD, cut_at Op hD, Set.indicator_apply]
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A <;> simp [h1, h2, Set.mem_prod, pairv, hz, ← hA]
  have ii (i j : HI.Link d) := (bd (Op i) (Op j)).indicator (mA.prod mA)
  have each (i j : HI.Link d) : zw D ε μ d J Op k n x (C86Q.duo (m,i) (m,j)) =
      ∫ p, (A ×ˢ A).indicator (fun p => pairv β Y (Op i) (Op j) p.1 p.2) p ∂(leb β).prod (leb β) := by
    have e : (C86Q.duo (m,i) (m,j) : Slot (Coord Empty (Pl d) (Fin n × HI.Link d))) = ![some (.inr (m,i)),some (.inr (m,j)),none,none] := by
      funext l; fin_cases l <;> rfl
    rw [e, ← ptw]
    refine zex_two (zw_ok Op hD k n x) (m,i) (m,j) ?_
    have := ii i j
    rw [← ptw] at this
    exact this
  simp only [each, ← integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => (integral_finset_sum _ fun j _ => (ii i j).const_mul _).symm,
    ← integral_finset_sum _ fun i _ => integrable_finset_sum _ fun j _ => (ii i j).const_mul _]
  have hW := D84P.weighted_herm Op w hO
  have s (p : ℝ × ℝ) : ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * (A ×ˢ A).indicator (fun p => pairv β Y (Op i) (Op j) p.1 p.2) p =
      A.indicator (fun s => A.indicator (fun t => ((pf β Y * D84P.heat β Y (D84P.weighted Op w) |s-t| : ℝ) : ℂ)) p.2) p.1 := by
    rw [← ind_two A fun p => ((pf β Y * D84P.heat β Y (D84P.weighted Op w) |p.1-p.2| : ℝ) : ℂ)]
    by_cases hp : p ∈ A ×ˢ A
    · simp only [Set.indicator_of_mem hp]
      rw [← pairv_heat hY hW, ← pairv_sum]
      push_cast; rfl
    · simp [Set.indicator_of_notMem hp]
  simp only [s]
  have i2 : Integrable (fun p : ℝ × ℝ => A.indicator (fun s => A.indicator (fun t => ((pf β Y * D84P.heat β Y (D84P.weighted Op w) |s-t| : ℝ) : ℂ)) p.2) p.1) ((leb β).prod (leb β)) := by
    have := (bd (D84P.weighted Op w) (D84P.weighted Op w)).indicator (mA.prod mA)
    refine this.congr (ae_of_all _ fun p => ?_)
    change (A ×ˢ A).indicator _ p = _
    rw [ind_two]
    simp only [pairv_heat hY hW]
  rw [integral_prod _ i2]
  have inn (s : ℝ) : ∫ t, A.indicator (fun s => A.indicator (fun t => ((pf β Y * D84P.heat β Y (D84P.weighted Op w) |s-t| : ℝ) : ℂ)) t) s ∂leb β =
      A.indicator (fun s => (D.τ : ℂ) * ∫ v in x m..x (m+1), ((pf β Y * D84P.heat β Y (D84P.weighted Op w) |s-(D.τ*v + D.τ*k)| : ℝ) : ℂ)) s := by
    by_cases hs : s ∈ A
    · simp only [Set.indicator_of_mem hs]
      exact bin_int hD h hk m _
    · simp [Set.indicator_of_notMem hs]
  simp only [inn]
  rw [bin_int hD h hk m]
  unfold D84P.rectangle
  have ab (u v : ℝ) : |D.τ*u + D.τ*k - (D.τ*v + D.τ*k)| = D.τ * |u-v| := by
    rw [show D.τ*u + D.τ*k - (D.τ*v + D.τ*k) = D.τ*(u-v) by ring, abs_mul, abs_of_pos hD.τpos]
  simp only [ab, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul, ← Complex.ofReal_mul]
  congr 1
  ring
end win
#print axioms zex_one
#print axioms zex_two
#print axioms zw_one_sum
#print axioms zw_two
end FH.W17
