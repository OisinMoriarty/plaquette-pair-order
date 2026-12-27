/-
FH.Q_Empty (R7: the refutations `sh_mok, sh_sok, not_D7c, not_Asm14R_E` are taken out, since `StateOk.supp` excludes the shifted state: `sh_not_ok`): **the term with empty support**. `FH.PotOk` does not bound `Φ ∅` (the norm (A1) sums over supports that contain a cell), and `∅` is inside every box, so in the open convention `Φ ∅` multiplies
the kernel of EVERY box, large or small, by one arbitrary constant. Statements of Part D whose constants do not depend on the state are therefore false as encoded:
`not_D7c`: the field `d7` of `Asm14R` fails as soon as one state satisfies the standing conditions; `not_Asm14R_E`: hence `Asm14R` is contradictory, whatever is done about the order of the caps.
Encoding fault, not a fault of the text (B.D5: "contains everything `Φ_X` reads"); same as `FH.BR_Empty` for Part B. Correction: `Φ ∅ h = 0` (`NoE`).
No axioms, no `sorry`.
-/
import FH.X_PartD
import FH.HX_WP
import FH.HX_WY
import FH.Z_Fill14
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace FH.QE
open FH FH.DR FH.X FH.HX.Sh FH.Z FH.Fin
variable {P₀ : Params} {c : DConst} {Pal : Palette}
local notation "er" => ENNReal.ofReal

/-- the correction: no term of empty support -/
def NoE (S : State) : Prop := ∀ h, S.Φ ∅ h = 0
open Classical in
/-- the potential with a constant on the empty support -/
def shΦ (M : ℝ) (Φ : Potential) : Potential := fun X h => Φ X h + if X = ∅ then M else 0
def sh (M : ℝ) (S : State) : State := { S with Φ := shΦ M S.Φ }

theorem sh_pot {P : Params} {Φ : Potential} (M : ℝ) (h : PotOk P Φ) : PotOk P (shΦ M Φ) := by
  classical
  obtain ⟨a1, ⟨β, b1, b2⟩, a3, a4, a5, a6⟩ := h
  refine ⟨fun X h h' hX => by unfold shΦ; rw [a1 X h h' hX], ⟨fun X => β X + if X = ∅ then |M| else 0, fun X h => ?_, fun z S hS => ?_⟩, a3, fun a j X h h1 h2 => ?_, fun X h hh => ?_, fun X h hh => ?_⟩
  · unfold shΦ
    refine (abs_add_le _ _).trans (add_le_add (b1 X h) ?_)
    split_ifs <;> simp
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun X hX => ?_)) (b2 z S hS)
    have : X ≠ ∅ := by rintro rfl; simpa using hS _ hX
    show _ * (β X + _) = _; rw [if_neg this, add_zero]
  · unfold shΦ; rw [a4 a j X h h1 h2]
    have : shiftCells a j X = ∅ ↔ X = ∅ := by unfold shiftCells; exact Finset.image_eq_empty
    simp only [this]
  · unfold shΦ; rw [a5 X h hh]; simp only [Finset.image_eq_empty]
  · obtain ⟨a, ha, hp, u, hu, z, hz, h1⟩ := hh
    have : X ≠ ∅ := by rintro rfl; simp at hz
    unfold shΦ; rw [a6 X h ⟨a, ha, hp, u, hu, z, hz, h1⟩, if_neg this, add_zero]
theorem sh_meas {Φ : Potential} (M : ℝ) (h : DR.MeasOk Φ) : DR.MeasOk (shΦ M Φ) := fun X w n us => (h X w n us).add_const _
theorem sh_sh (M : ℝ) (S : State) : sh (-M) (sh M S) = S := by
  unfold sh shΦ; cases S; simp only [State.mk.injEq, true_and, and_true]
  funext X h; split_ifs <;> simp

theorem open_sh {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (M : ℝ) (Q : Box) (h : History) : PhiOpen (shΦ M Φ) Q h = PhiOpen Φ Q h + M := by
  classical
  have s1 : Summable fun X => if Q.inside X then Φ X h else 0 := by have := sel_summable hΦ Q .open_ h; exact this
  have h0 : Q.inside ∅ := fun z hz => by simp at hz
  have e : ∀ X, (if Q.inside X then shΦ M Φ X h else 0) = (if Q.inside X then Φ X h else 0) + if X = ∅ then M else 0 := fun X => by
    unfold shΦ
    by_cases h1 : X = ∅
    · subst h1; simp [h0]
    · simp [h1]
  unfold PhiOpen
  simp only [e]
  rw [s1.tsum_add (summable_of_ne_finset_zero (s := {∅}) fun X hX => if_neg (by simpa using hX)), tsum_ite_eq]
theorem zfree_sh {S : State} (hS : PotOk S.P S.Φ) (M : ℝ) (Q : Box) (lam : Record) : Zfree (sh M S) 0 .open_ Q lam = er (Real.exp M) * Zfree S 0 .open_ Q lam := by
  classical
  unfold Zfree Zcirc kernel
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ts => ?_
  unfold weight
  dsimp only
  split_ifs with h
  · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
    congr 1
    have : PhiOn (sh M S).Φ Q .open_ ⟨lam.wlo, allActs lam.timed ts ev⟩ = PhiOn S.Φ Q .open_ ⟨lam.wlo, allActs lam.timed ts ev⟩ + M := open_sh hS M Q _
    rw [this, ← add_assoc, Real.exp_add, ← mul_assoc, mul_comm _ (Real.exp M)]; rfl
  · rw [mul_zero]
theorem logZ_mul (M : ℝ) (z : ℝ≥0∞) : logZ (er (Real.exp M) * z) = M + logZ z := by
  have p := Real.exp_pos M
  have p0 : er (Real.exp M) ≠ 0 := by simpa using p
  unfold logZ
  by_cases h0 : z = 0
  · rw [if_pos h0, if_pos (by rw [h0, mul_zero]), EReal.add_bot]
  by_cases h1 : z = ⊤
  · rw [if_neg h0, if_pos h1, h1, ENNReal.mul_top p0, if_neg ENNReal.top_ne_zero, if_pos rfl, EReal.coe_add_top]
  · rw [if_neg h0, if_neg h1, if_neg (mul_ne_zero p0 h0), if_neg (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h1), ENNReal.toReal_mul, ENNReal.toReal_ofReal p.le,
      Real.log_mul p.ne' (ENNReal.toReal_pos h0 h1).ne', Real.log_exp, EReal.coe_add]
theorem sup_sh {S : State} (hS : PotOk S.P S.Φ) (M str : ℝ) (Q : Box) : openSup (sh M S) str Q 0 ≤ M + openSup S str Q 0 := by
  unfold openSup
  refine iSup₂_le fun lam h => ?_
  rw [zfree_sh hS, logZ_mul]
  exact add_le_add le_rfl (le_iSup₂_of_le lam h le_rfl)
/-- the free kernel is finite -/
theorem phi_bd {P : Params} {Φ : Potential} (hΦ : PotOk P Φ) (Q : Box) : ∃ K : ℝ, ∀ h, PhiOpen Φ Q h ≤ K := by
  classical
  obtain ⟨β, h1, h2⟩ := hΦ.norm
  have h0 : ∀ X, 0 ≤ β X := beta_nn (P := P) h1
  let g : Finset Cell → ℝ := fun X => (if ∃ z ∈ bxc Q, z ∈ X then β X else 0) + if X = ∅ then β ∅ else 0
  have sg : Summable g := (supp_sum h0 h2 (bxc Q)).1.add (summable_of_ne_finset_zero (s := {∅}) fun X hX => if_neg (by simpa using hX))
  refine ⟨∑' X, g X, fun h => ?_⟩
  have s1 : Summable fun X => if Q.inside X then Φ X h else 0 := by have := sel_summable hΦ Q .open_ h; exact this
  refine Summable.tsum_le_tsum (fun X => ?_) s1 sg
  have nn : 0 ≤ (if ∃ z ∈ bxc Q, z ∈ X then β X else 0) := by split_ifs; exacts [h0 X, le_rfl]
  have nn' : 0 ≤ (if X = ∅ then β ∅ else 0) := by split_ifs; exacts [h0 _, le_rfl]
  by_cases hs : Q.inside X
  · rw [if_pos hs]
    have b := (le_abs_self _).trans (h1 X h)
    rcases X.eq_empty_or_nonempty with rfl | hX
    · simp only [g]; simp only [if_true] at nn' ⊢; linarith
    · simp only [g]; rw [if_pos (sel_cells (e := .open_) hs hX)]; linarith
  · rw [if_neg hs]; exact add_nonneg nn nn'
theorem zfree_fin {S : State} (hS : PotOk S.P S.Φ) (Q : Box) (lam : Record) : Zfree S 0 .open_ Q lam ≠ ⊤ := by
  classical
  obtain ⟨K, hK⟩ := phi_bd hS Q
  have hτ := S.P.hτ
  have hlt : Q.t0 < Q.t1 := by unfold Box.t1; linarith [Q.hlen]
  set F := okEv Q.sites
  set T : ℝ := Real.exp (S.P.τ * |S.P.μ| * (2 * Q.sites.card * Q.len) + K) with hT
  let κ : FreeEvent → ℝ≥0∞ := fun ev => if ev ∈ F then er (S.P.τ) else 0
  have hκ : ∑' ev, κ ev ≤ er (S.P.τ * F.card) := by
    rw [tsum_eq_sum (s := F) fun ev h => if_neg h, Finset.sum_congr rfl fun ev h => if_pos h, Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (le_trans ?_ (HX.Cu.exp_sum κ hlt (by positivity) hκ (er T)))
  unfold Zfree Zcirc kernel
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun ev => ?_
  change ∫⁻ ts in Sx Q.t0 Q.t1 n, _ ≤ _
  refine lintegral_mono fun ts => ?_
  unfold weight
  dsimp only
  split_ifs with h
  swap; · exact zero_le _
  have am : ∀ i, 0 ≤ amplitude S.P 0 (ev i) ∧ amplitude S.P 0 (ev i) ≤ S.P.τ := fun i => by
    cases ev i with
    | move => simp only [amplitude]; constructor <;> linarith
    | pin => simp only [amplitude]; constructor <;> simp <;> linarith
  have e1 : ∏ i, κ (ev i) = er (∏ i : Fin n, S.P.τ) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun _ _ => hτ.le]
    exact Finset.prod_congr rfl fun i _ => if_pos (mem_okEv (h.1 i))
  rw [e1, ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm T]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul (Finset.prod_le_prod (fun i _ => (am i).1) fun i _ => (am i).2) ?_ (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => hτ.le))
  refine Real.exp_le_exp.2 ?_
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine add_le_add ?_ (hK _)
  set o := occupation Q lam.wlo (allActs lam.timed ts ev)
  have ho : |o| ≤ 2 * Q.sites.card * Q.len := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Q.t0) (b := Q.t1) (C := 2 * Q.sites.card) (f := fun t => (count Q.sites (wordAt lam.wlo (allActs lam.timed ts ev) t) : ℝ)) fun t _ => by
      have h := count_bounds Q.sites (wordAt lam.wlo (allActs lam.timed ts ev) t)
      have a : (0 : ℝ) ≤ count Q.sites (wordAt lam.wlo (allActs lam.timed ts ev) t) := by exact_mod_cast h.1
      have b : (count Q.sites (wordAt lam.wlo (allActs lam.timed ts ev) t) : ℝ) ≤ 2 * Q.sites.card := by exact_mod_cast h.2
      rw [Real.norm_eq_abs, abs_of_nonneg a]; exact b
    rw [show Q.t1 - Q.t0 = Q.len by unfold Box.t1; ring, abs_of_pos Q.hlen] at this
    exact this
  calc S.P.τ * S.P.μ * o ≤ |S.P.τ * S.P.μ * o| := le_abs_self _
    _ = S.P.τ * |S.P.μ| * |o| := by rw [abs_mul, abs_mul, abs_of_pos hτ]
    _ ≤ _ := by gcongr
/-- a uniform lower bound for one box is impossible -/
theorem no_lower {S : State} (hS : PotOk S.P S.Φ) (Q : Box) (lam : Record) (x : ℝ) : ∃ M, ¬ lower x (Zfree (sh M S) 0 .open_ Q lam) := by
  by_contra hc
  push_neg at hc
  have fin := zfree_fin hS Q lam
  set z := Zfree S 0 .open_ Q lam with hz
  have h := hc (x - 1 - Real.log z.toReal)
  unfold lower at h
  rw [zfree_sh hS, logZ_mul, ← hz] at h
  unfold logZ at h
  split_ifs at h with h0
  · rw [EReal.add_bot] at h; exact absurd (le_bot_iff.1 h) (EReal.coe_ne_bot _)
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h; linarith

/-- R7: `StateOk` has the field `supp`, so the shifted state is NOT a state of Part D: the refutations `not_D7c`, `not_Asm14R_E` of the original file do not apply any more -/
theorem sh_not_ok {S : State} {M : ℝ} (hM : M ≠ 0) (hS : Supp S.Φ) : ¬ StateOk P₀ c (sh M S) := fun h => by
  let h0 : History := ⟨fun _ => .e, []⟩
  have a := h.supp.1 h0
  have b := hS.1 h0
  simp only [sh, shΦ, b, if_true, zero_add] at a
  exact hM a
end FH.QE
#print axioms FH.QE.sh_not_ok
