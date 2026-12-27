/-
FH.HX_WY: **Lemma B.7(2), integrated**: the kernel of a box against the kernels of the pieces of a division; the crossing moves of one chosen piece are kept as an integral (`cut_int`). No axioms, no `sorry`.
-/
import FH.HX_WX
import FH.DR_Upper
import FH.BR_C9
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FH FH.HX.Sh FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
theorem Sx_vol {a b : ℝ} (h : a < b) (n : ℕ) : volume (Sx a b n) ≤ er ((b - a) ^ n / n.factorial) := by
  have := DR.simplex_vol (⟨0, 0, 0, 0, a, b - a, 0, ⟨(0, 0), true, true, true⟩, sub_pos.2 h⟩ : Box) n
  unfold simplex at this; unfold Sx
  simpa [Box.t1] using this
/-- exponential series of a rate that does not depend on the time -/
theorem exp_sum {E : Type} (κ : E → ℝ≥0∞) {A a b : ℝ} (h : a < b) (hA : 0 ≤ A) (hκ : ∑' e, κ e ≤ er A) (T : ℝ≥0∞) :
    ∑' n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, T * ∏ i, κ (ev i) ≤ T * er (Real.exp (A * (b - a))) := by
  have h0 : 0 ≤ b - a := by linarith
  have term : ∀ n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, T * ∏ i, κ (ev i) ≤ T * er ((A * (b - a)) ^ n / n.factorial) := fun n => by
    simp only [setLIntegral_const, mul_assoc]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, BR.tsum_fin_prod κ n]
    refine mul_le_mul_left' ((mul_le_mul' (pow_le_pow_left₀ (zero_le _) hκ n) (Sx_vol h n)).trans (le_of_eq ?_)) _
    rw [← ENNReal.ofReal_pow hA, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [mul_pow]; ring
  refine (ENNReal.tsum_le_tsum term).trans ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_mul_left' ?_ _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) (Real.summable_pow_div_factorial _), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
theorem J_up {a b : ℝ} (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) : J a b (FH.HX.Sh.up W) = ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n, W n ts ev :=
  tsum_congr fun n => tsum_congr fun ev => setLIntegral_congr_fun (Sx_meas a b n) fun ts hts => up_eq W ev hts.1
theorem J_tsum {a b : ℝ} {C : Type} [Countable C] {G : C → Multiset Ev → ℝ≥0∞} (hG : ∀ c, MM (G c)) : J a b (fun M => ∑' c, G c M) = ∑' c, J a b (G c) := by
  unfold J
  have : ∀ n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n, ∑' c, G c (ms ts ev) = ∑' c, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n, G c (ms ts ev) := fun n => by
    rw [ENNReal.tsum_comm]; exact tsum_congr fun ev => lintegral_tsum fun c => (hG c n ev).aemeasurable
  rw [tsum_congr this, ENNReal.tsum_comm]
instance (R : Finset Site) : Finite (Wd R) := by
  refine Finite.of_injective (β := R → Letter × Letter) (fun c x => (c.1.1 x, c.1.2 x)) fun c c' h => ?_
  refine Subtype.ext (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
  · by_cases hx : x ∈ R
    · exact congrArg Prod.fst (congrFun h ⟨x, hx⟩)
    · rw [(c.2 x hx).1, (c'.2 x hx).1]
  · by_cases hx : x ∈ R
    · exact congrArg Prod.snd (congrFun h ⟨x, hx⟩)
    · rw [(c.2 x hx).2, (c'.2 x hx).2]
theorem Wd_sum (R : Finset Site) (T : ℝ≥0∞) : ∑' _ : Wd R, T ≤ 16 ^ R.card * T := by
  classical
  have inj : Function.Injective fun (c : Wd R) (x : R) => (c.1.1 x, c.1.2 x) := fun c c' h => by
    refine Subtype.ext (Prod.ext (funext fun x => ?_) (funext fun x => ?_))
    · by_cases hx : x ∈ R
      · exact congrArg Prod.fst (congrFun h ⟨x, hx⟩)
      · rw [(c.2 x hx).1, (c'.2 x hx).1]
    · by_cases hx : x ∈ R
      · exact congrArg Prod.snd (congrFun h ⟨x, hx⟩)
      · rw [(c.2 x hx).2, (c'.2 x hx).2]
  refine (ENNReal.tsum_comp_le_tsum_of_injective inj fun _ => T).trans (le_of_eq ?_)
  rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe]
  rw [show Fintype.card Letter = 4 from rfl]; push_cast; norm_num
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
/-- the pieces have unrestricted walls -/
theorem recP_unr (D : Dv I B Q S) {i} (hi : i ∈ I) {lam : Record} (hU : FHG.Unrestr Q lam) (L : List Ev) (u v : Word) : FHG.Unrestr (B i) (recP (B i) lam L u v) := by
  classical
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · obtain ⟨h1, h2⟩ := List.mem_filter.1 h
    obtain ⟨h2, h3, h4⟩ := of_decide_eq_true h2
    obtain ⟨k, -, -, -, f, hf⟩ := hU a h1
    refine ⟨k, h2, h3, h4, f, le_trans ?_ hf⟩
    obtain ⟨s1, s2, s3⟩ := D.sub i hi
    have ne1 : a.u.x ∈ Finset.Ico (B i).x1 ((B i).x1 + (B i).L1) ×ˢ Finset.Ico (B i).x2 ((B i).x2 + (B i).L2) := h2
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 ne1
    rw [Finset.mem_Ico] at p1 p2
    have c1 : ((B i).x1, (B i).x2) ∈ (B i).sites := Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩⟩
    have c2 : ((B i).x1 + (B i).L1 - 1, (B i).x2 + (B i).L2 - 1) ∈ (B i).sites := Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, Finset.mem_Ico.2 ⟨by omega, by omega⟩⟩
    obtain ⟨q1, q2⟩ := Finset.mem_product.1 (s1 c1)
    obtain ⟨q3, q4⟩ := Finset.mem_product.1 (s1 c2)
    simp only [Finset.mem_Ico] at q1 q2 q3 q4
    have r1 : (Q.x1 : ℝ) ≤ (B i).x1 := by exact_mod_cast q1.1
    have r2 : (Q.x2 : ℝ) ≤ (B i).x2 := by exact_mod_cast q2.1
    have r3 : ((B i).x1 : ℝ) + (B i).L1 ≤ Q.x1 + Q.L1 := by
      have h : (B i).x1 + (B i).L1 ≤ Q.x1 + Q.L1 := by omega
      exact_mod_cast h
    have r4 : ((B i).x2 : ℝ) + (B i).L2 ≤ Q.x2 + Q.L2 := by
      have h : (B i).x2 + (B i).L2 ≤ Q.x2 + Q.L2 := by omega
      exact_mod_cast h
    cases f <;> simp only [faceDepth] <;> linarith
  · obtain ⟨y, -, hy⟩ := List.mem_flatMap.1 h
    unfold hv1 at hy
    cases h' : y.2 with
    | pin => rw [h'] at hy; simp at hy
    | move x o p q p' q' =>
      rw [h'] at hy; dsimp only at hy
      have mm : ∀ x ∈ (B i).sites, (B i).x1 ≤ x.1 ∧ x.1 < (B i).x1 + (B i).L1 ∧ (B i).x2 ≤ x.2 ∧ x.2 < (B i).x2 + (B i).L2 := fun x hx => by
        obtain ⟨a1, a2⟩ := Finset.mem_product.1 hx
        rw [Finset.mem_Ico] at a1 a2; exact ⟨a1.1, a1.2, a2.1, a2.2⟩
      have mi : ∀ x : Site, (B i).x1 ≤ x.1 ∧ x.1 < (B i).x1 + (B i).L1 ∧ (B i).x2 ≤ x.2 ∧ x.2 < (B i).x2 + (B i).L2 → x ∈ (B i).sites := fun x h => Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨h.1, h.2.1⟩, Finset.mem_Ico.2 h.2.2⟩
      by_cases h1 : (B i).t0 < y.1 ∧ y.1 < (B i).t1
      swap; · rw [if_neg h1] at hy; simp at hy
      rw [if_pos h1] at hy
      by_cases h2 : x ∈ (B i).sites ∧ FH.nbr x o ∉ (B i).sites
      · rw [if_pos h2] at hy
        rw [List.mem_singleton.1 hy]
        refine ⟨rfl, h2.1, h1.1, h1.2, if o then .x1hi else .x2hi, ?_⟩
        have a1 := mm x h2.1
        have a2 := h2.2
        cases o
        · have : (B i).x2 + (B i).L2 ≤ x.2 + 1 := by by_contra hc; exact a2 (mi _ (by simp only [FH.nbr, Bool.false_eq_true, if_false]; omega))
          have : ((B i).x2 : ℝ) + (B i).L2 ≤ x.2 + 1 := by exact_mod_cast this
          simp only [Bool.false_eq_true, if_false, faceDepth]; linarith
        · have : (B i).x1 + (B i).L1 ≤ x.1 + 1 := by by_contra hc; exact a2 (mi _ (by simp only [FH.nbr, if_true]; omega))
          have : ((B i).x1 : ℝ) + (B i).L1 ≤ x.1 + 1 := by exact_mod_cast this
          simp only [if_true, faceDepth]; linarith
      · rw [if_neg h2] at hy
        by_cases h3 : x ∉ (B i).sites ∧ FH.nbr x o ∈ (B i).sites
        swap; · rw [if_neg h3] at hy; simp at hy
        rw [if_pos h3] at hy
        rw [List.mem_singleton.1 hy]
        refine ⟨rfl, h3.2, h1.1, h1.2, if o then .x1lo else .x2lo, ?_⟩
        have a1 := mm _ h3.2
        have a2 := h3.1
        cases o
        · simp only [FH.nbr, Bool.false_eq_true, if_false] at a1
          have : x.2 + 1 ≤ (B i).x2 := by by_contra hc; exact a2 (mi _ (by omega))
          have : (x.2 : ℝ) + 1 ≤ (B i).x2 := by exact_mod_cast this
          simp only [FH.nbr, Bool.false_eq_true, if_false, faceDepth]; push_cast; linarith
        · simp only [FH.nbr, if_true] at a1
          have : x.1 + 1 ≤ (B i).x1 := by by_contra hc; exact a2 (mi _ (by omega))
          have : (x.1 : ℝ) + 1 ≤ (B i).x1 := by exact_mod_cast this
          simp only [FH.nbr, if_true, faceDepth]; push_cast; linarith
/-- supremum of the open kernel over unrestricted walls -/
def SS (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (B : Box) : ℝ≥0∞ := ⨆ (lam : Record) (_ : FHG.Unrestr B lam), FHG.Zo P g b Φ .open_ B lam
theorem inP_meas (B : Box) (e : FreeEvent) : MeasurableSet {t : ℝ | inP B t e} := by
  by_cases h : ∀ u ∈ e.units, u.x ∈ B.sites
  · rw [show {t : ℝ | inP B t e} = Set.Ioo B.t0 B.t1 by ext t; simp [inP, h]; exact fun _ _ u hu => h u hu]; exact measurableSet_Ioo
  · rw [show {t : ℝ | inP B t e} = ∅ by ext t; simp only [inP, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]; exact fun h' => h h'.1]; exact MeasurableSet.empty
theorem Cr_meas (I : Finset ι) (B : ι → Box) (e : FreeEvent) : MeasurableSet {t : ℝ | Cr I B t e} := by
  rw [show {t : ℝ | Cr I B t e} = ⋂ i ∈ I, {t | inP (B i) t e}ᶜ by ext t; simp [Cr]]
  exact Finset.measurableSet_biInter _ fun i _ => (inP_meas (B i) e).compl
theorem Kc_meas (B : Box) (e : FreeEvent) : MeasurableSet {t : ℝ | Kc B t e} := by
  by_cases h : ∃ t, Kc B t e
  · obtain ⟨t, h⟩ := h
    obtain ⟨-, x, o, a, b, a', b', rfl, hn⟩ := h.cross
    rw [show {t : ℝ | Kc B t (.move x o a b a' b')} = Set.Ioo B.t0 B.t1 from Set.ext fun t => ⟨fun h => h.cross.1, fun h => Kc.of h hn⟩]; exact measurableSet_Ioo
  · push_neg at h
    rw [show {t : ℝ | Kc B t e} = ∅ from Set.eq_empty_of_forall_notMem h]; exact MeasurableSet.empty
theorem Zo_J (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (B : Box) (lam : Record) : FHG.Zo P g b Φ .open_ B lam = J B.t0 B.t1 (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ B .open_ []) B lam.wlo lam.whi lam.timed)) := by
  rw [J_up]; unfold FHG.Zo FHG.ZoF FHG.kernelF; simp only [mul_one]; rfl
theorem ampL_le {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {R : Finset Site} {y : Ev} (h : y.2.ok R) : ampL P g b y ≤ 2 * P.τ := by
  refine (amp_rate h).trans ?_
  refine le_trans ?_ (rate_le P hb y.2)
  exact mul_le_of_le_one_left (rate_nonneg P b y.2) (pow_le_one₀ g0 g1)
theorem ampL_nn {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (y : Ev) : 0 ≤ ampL P g b y := mul_nonneg (by have := P.hτ; cases y.2 <;> simp only [amplitude] <;> positivity) (Real.exp_pos _).le
theorem prodL {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) {n : ℕ} (s : Fin n → ℝ) (ev : Fin n → FreeEvent) : er ((lst s ev).map (ampL P g b)).prod = ∏ i, er (ampL P g b (s i, ev i)) := by
  rw [List.map_ofFn, List.prod_ofFn]; exact ENNReal.ofReal_prod_of_nonneg fun i _ => ampL_nn g0 _
/-- the integrand of the kept crossing moves of the piece `i0` -/
def coreF (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (Q B0 : Box) (lam : Record) (φ : List Action → ℝ≥0∞) {k : ℕ} (s : Fin k → ℝ) (e1 : Fin k → FreeEvent) : ℝ≥0∞ :=
  ind (∀ i, Kc B0 (s i) (e1 i)) * (ind (∀ i, (e1 i).ok Q.sites) * er ((lst s e1).map (ampL P g b)).prod * φ (hv B0 (lst s e1))) *
    ∑' c : Wd B0.sites, FHG.Zo P g b Φ .open_ B0 (recP B0 lam (lst s e1) c.1.1 c.1.2)
open Classical in
/-- **B.7(2), integrated** -/
theorem cut_int (D : Dv I B Q S) {i0 : ι} (hi0 : i0 ∈ I) {P : Params} {g : ℝ} {b : Fin 3 → ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) (hb : FHG.n3 b ≤ 1) {ε₀ : ℝ} {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε₀ Φ) {e : FHG.ExtM}
    {lam : Record} (hU : FHG.Unrestr Q lam) (he : FHGR.U.ExtOk e Q lam) (φ : List Action → ℝ≥0∞) (hφ : ∀ (n : ℕ) (ev : Fin n → FreeEvent), Measurable fun ts : Fin n → ℝ => φ (hv (B i0) (lst ts ev)))
    {Cs : Finset Site} (hC : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs) :
    FHG.ZoF P g b Φ e Q lam (fun fl => φ (hv (B i0) (lst fl.2.1 fl.2.2))) ≤
      ∑' k : ℕ, ∑' e1 : Fin k → FreeEvent, ∫⁻ s in Sx Q.t0 Q.t1 k, (er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) * er (Real.exp (2 * P.τ * (evs Cs).card * (Q.t1 - Q.t0))) * ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SS P g b Φ (B i))) * coreF P g b Φ Q (B i0) lam φ s e1 := by
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  have hτ := P.hτ
  let W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞ := fun n ts ev => Wk P g b (FHG.PhiOnM Φ Q e []) Q lam.wlo lam.whi lam.timed n ts ev * φ (hv (B i0) (lst ts ev))
  have mW : ∀ n ev, Measurable fun ts => W n ts ev := fun n ev => (FH.P.weight_meas hΦ.toPotOkM P g b Q e lam.wlo lam.whi lam.timed ev).mul (hφ n ev)
  have mG : MM (FH.HX.Sh.up W) := up_meas W mW
  have e0 : FHG.ZoF P g b Φ e Q lam (fun fl => φ (hv (B i0) (lst fl.2.1 fl.2.2))) = J Q.t0 Q.t1 (FH.HX.Sh.up W) := by rw [J_up]; rfl
  have pK := Kc_meas (B i0)
  have pC := Cr_meas I B
  have nK : ∀ ev, MeasurableSet {t : ℝ | ¬ Kc (B i0) t ev} := fun ev => (pK ev).compl
  have nC : ∀ ev, MeasurableSet {t : ℝ | ¬ Cr I B t ev} := fun ev => (pC ev).compl
  rw [e0, shuffleT mG Q.t0 Q.t1 pK]
  set K := er (Real.exp (2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀))) with hK
  set A : ℝ := 2 * P.τ * (evs Cs).card with hA
  set R := ∏ i ∈ I.erase i0, (16 ^ (B i).sites.card * SS P g b Φ (B i)) with hR
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ evs Cs then er (2 * P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er A := by
    rw [tsum_eq_sum (s := evs Cs) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, hA, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the innermost integral
  have key : ∀ (k : ℕ) (e1 : Fin k → FreeEvent) (s1 : Fin k → ℝ), s1 ∈ Sx Q.t0 Q.t1 k → (∀ i, s1 i ∉ S) →
      ind (∀ i, Kc (B i0) (s1 i) (e1 i)) * J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + M)) ≤ (K * er (Real.exp (A * (Q.t1 - Q.t0))) * R) * coreF P g b Φ Q (B i0) lam φ s1 e1 := by
    intro k e1 s1 hs1 hS1
    by_cases c1 : ∀ i, Kc (B i0) (s1 i) (e1 i)
    swap; · rw [ind_f c1, zero_mul]; exact zero_le _
    rw [ind_t c1, one_mul]
    unfold coreF; rw [ind_t c1, one_mul]
    set X1 := ind (∀ i, (e1 i).ok Q.sites) * er ((lst s1 e1).map (ampL P g b)).prod * φ (hv (B i0) (lst s1 e1)) with hX1
    set C0 := ∑' c : Wd (B i0).sites, FHG.Zo P g b Φ .open_ (B i0) (recP (B i0) lam (lst s1 e1) c.1.1 c.1.2) with hC0
    have mG1 : MM fun M => ind (∀ x ∈ M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + M) := (mG.addl s1 e1).indmul (p := fun t ev => ¬ Kc (B i0) t ev) nK
    rw [shuffleT mG1 Q.t0 Q.t1 pC]
    set T := K * X1 * (C0 * R) with hT
    refine le_trans ?_ ((exp_sum κ hlt (by positivity) hκ T).trans (le_of_eq ?_))
    swap; · rw [hT]; ring
    refine ENNReal.tsum_le_tsum fun m => ENNReal.tsum_le_tsum fun e2 => ?_
    have fin : (S ∪ Set.range s1).Finite := D.cnt.union (Set.finite_range _)
    refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ m)).2 ((ne_ae' fin.countable).mono fun s2 h2 hs2 => ?_))
    by_cases c2 : ∀ i, Cr I B (s2 i) (e2 i)
    swap; · rw [ind_f c2, zero_mul]; exact zero_le _
    rw [ind_t c2, one_mul]
    by_cases c2' : ∀ i, ¬ Kc (B i0) (s2 i) (e2 i)
    swap
    · refine le_trans (le_of_eq ?_) (zero_le _)
      have : ∀ M : Multiset Ev, ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * (ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + (ms s2 e2 + M))) = 0 := fun M => by
        rw [show ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) = 0 from ind_f fun h => c2' ((ms_forall (p := fun t ev => ¬ Kc (B i0) t ev)).1 fun x hx => h x (Multiset.mem_add.2 (Or.inl hx))), zero_mul, mul_zero]
      rw [J_congr this]; unfold J; simp
    -- the pieces
    let H : ι → Multiset Ev → ℝ≥0∞ := fun i M => ∑' c : Wd (B i).sites, FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed) M
    have mH' : ∀ i (c : Wd (B i).sites), MM (FH.HX.Sh.up (Wk P g b (FHG.PhiOnM Φ (B i) .open_ []) (B i) c.1.1 c.1.2 (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2).timed)) := fun i c =>
      up_meas _ fun n ev => FH.P.weight_meas hΦ.toPotOkM P g b (B i) .open_ _ _ _ ev
    have mH : ∀ i, MM (H i) := fun i n ev => Measurable.ennreal_tsum fun c => mH' i c n ev
    set X2 := ind (∀ i, (e2 i).ok Q.sites) * er ((lst s2 e2).map (ampL P g b)).prod with hX2
    have b1 : J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, ¬ Cr I B x.1 x.2) * (ind (∀ x ∈ ms s2 e2 + M, ¬ Kc (B i0) x.1 x.2) * FH.HX.Sh.up W (ms s1 e1 + (ms s2 e2 + M)))) ≤
        J Q.t0 Q.t1 (fun M => (K * X1 * X2) * (ind (∀ x ∈ M, ∃ i ∈ I, inP (B i) x.1 x.2) * ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2))) := by
      refine J_le (fin.union (Set.finite_range s2)).countable fun n t ev ht hS => ?_
      by_cases c3 : ∀ x ∈ ms t ev, ¬ Cr I B x.1 x.2
      swap; · rw [ind_f c3, zero_mul]; exact zero_le _
      have c3' : ∀ x ∈ ms t ev, ∃ i ∈ I, inP (B i) x.1 x.2 := fun x hx => by have := c3 x hx; unfold Cr at this; push_neg at this; exact this
      rw [ind_t c3, one_mul, ind_t c3', one_mul]
      refine (mul_le_of_le_one_left (zero_le _) (ind_le _)).trans ?_
      refine (cut_ms D hi0 g0 hΦ hU he φ hs1.1 ?_ ?_ c1 (fun i => ⟨c2 i, c2' i⟩) ((ms_forall (p := fun t ev => ¬ Cr I B t ev)).1 c3)).trans (le_of_eq rfl)
      · rw [Multiset.map_add, Multiset.map_add]
        have n1 := ms_nodup (ev := e1) |>.2 hs1.1.injective
        have n2 := ms_nodup (ev := e2) |>.2 hs2.1.injective
        have n3 := ms_nodup (ev := ev) |>.2 ht.1.injective
        have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ), r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
          unfold ms at hr; rw [Multiset.map_map] at hr
          obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
        refine Multiset.nodup_add.2 ⟨n1, Multiset.nodup_add.2 ⟨n2, n3, ?_⟩, ?_⟩
        · refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
          obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
          exact hS j (Or.inr ⟨i, hj.symm⟩)
        · refine Multiset.disjoint_left.2 fun {r} h3 h4 => ?_
          obtain ⟨i, rfl⟩ := me _ _ _ h3
          rcases Multiset.mem_add.1 h4 with h4 | h4
          · obtain ⟨j, hj⟩ := me _ _ _ h4; exact h2 j (Or.inr ⟨i, hj.symm⟩)
          · obtain ⟨j, hj⟩ := me _ _ _ h4; exact hS j (Or.inl (Or.inr ⟨i, hj.symm⟩))
      · intro y hy
        rcases Multiset.mem_add.1 hy with hy | hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(hs1.2 i).1, (hs1.2 i).2, hS1 i⟩) y hy
        rcases Multiset.mem_add.1 hy with hy | hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(hs2.2 i).1, (hs2.2 i).2, fun h => h2 i (Or.inl h)⟩) y hy
        · exact (ms_forall (p := fun t _ => Q.t0 < t ∧ t < Q.t1 ∧ t ∉ S)).2 (fun i => ⟨(ht.2 i).1, (ht.2 i).2, fun h => hS i (Or.inl (Or.inl h))⟩) y hy
    refine b1.trans ?_
    have hI : ∀ ev, MeasurableSet {t : ℝ | ∃ i ∈ I, inP (B i) t ev} := fun ev => by
      rw [show {t : ℝ | ∃ i ∈ I, inP (B i) t ev} = ⋃ i ∈ I, {t | inP (B i) t ev} by ext; simp]
      exact Finset.measurableSet_biUnion _ fun i _ => inP_meas (B i) ev
    rw [J_mul (MM.indmul (G := fun M => ∏ i ∈ I, H i (M.filter fun x => inP (B i) x.1 x.2)) (fun n ev => Finset.measurable_prod _ fun i _ => ((mH i).filt (inP_meas (B i))) n ev) (p := fun t ev => ∃ i ∈ I, inP (B i) t ev) hI),
      J_classes Q.t0 Q.t1 (fun i => inP_meas (B i)) mH I fun i hi j hj t ev h h' => D.inj hi hj h h']
    have b2 : ∀ i ∈ I, J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ ∑' c : Wd (B i).sites, FHG.Zo P g b Φ .open_ (B i) (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2) := fun i hi => by
      refine (J_window (D.sub i hi).2.1 (D.sub i hi).2.2 (p := inP (B i)) (fun t ev h => h.2) (H i)).trans (le_of_eq ?_)
      rw [J_tsum (mH' i)]
      exact tsum_congr fun c => (Zo_J P g b Φ (B i) _).symm
    have b3 : ∏ i ∈ I, J Q.t0 Q.t1 (fun M => ind (∀ x ∈ M, inP (B i) x.1 x.2) * H i M) ≤ C0 * R := by
      rw [← Finset.mul_prod_erase I _ hi0]
      refine mul_le_mul' ((b2 i0 hi0).trans (le_of_eq ?_)) (Finset.prod_le_prod' fun i hi => (b2 i (Finset.mem_of_mem_erase hi)).trans ?_)
      · exact tsum_congr fun c => by rw [recP_app lam (lst_forall.2 c2')]
      · refine le_trans (ENNReal.tsum_le_tsum fun c => ?_) (Wd_sum _ _)
        exact le_iSup₂_of_le (recP (B i) lam (lst s1 e1 ++ lst s2 e2) c.1.1 c.1.2) (recP_unr D (Finset.mem_of_mem_erase hi) hU _ _ _) le_rfl
    have b4 : X2 ≤ ∏ i, κ (e2 i) := by
      by_cases ok : ∀ i, (e2 i).ok Q.sites
      swap; · rw [hX2, ind_f ok, zero_mul]; exact zero_le _
      rw [hX2, ind_t ok, one_mul, prodL g0]
      refine Finset.prod_le_prod' fun i _ => ?_
      simp only [κ]
      rw [if_pos (hC (s2 i) (e2 i) (hs2.2 i).1 (hs2.2 i).2 (fun h => h2 i (Or.inl h)) (ok i) (c2 i))]
      exact ENNReal.ofReal_le_ofReal (ampL_le (y := (s2 i, e2 i)) g0 g1 hb (ok i))
    calc _ ≤ K * X1 * (∏ i, κ (e2 i)) * (C0 * R) := mul_le_mul' (mul_le_mul_left' b4 _) b3
      _ = _ := by rw [hT]; ring
  refine ENNReal.tsum_le_tsum fun k => ENNReal.tsum_le_tsum fun e1 => ?_
  exact lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ k)).2 ((ne_ae' D.cnt.countable).mono fun s h hs => key k e1 s hs h))
end FH.HX.Cu
#print axioms FH.HX.Cu.cut_int
