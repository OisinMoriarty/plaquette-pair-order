/-
FH.HX_XA: an abstract system `Sys L n` (Hamiltonian, pair operators, translations, charge) and Steps 4 and 5 of Proposition H.15 for it: port of FH.HX_TD, FH.HX_TF.
The electron model `Hmu D L ε μ`, with failures, is an instance (`sysF`, FH.HX_XC).
-/
import FH.HX_TH
import FH.HR_Canon

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (chI moI char_inj sumI cG cJ)

/-- Hamiltonian `H`, pair operators `b x`, translations `U a`, charge `N` -/
class Sys (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] where
  H : Matrix n n ℂ
  b : Site L → Matrix n n ℂ
  U : Site L → Matrix n n ℂ
  N : Matrix n n ℂ
  hh : Herm H
  u1 : ∀ a, U a * (U a)ᴴ = 1
  u2 : ∀ a, (U a)ᴴ * U a = 1
  UH : ∀ a, U a * H * (U a)ᴴ = H
  Ub : ∀ a x, U a * b x * (U a)ᴴ = b (x - a)
  Nh : Herm N
  NH : N * H = H * N
  Nb : ∀ x, brk N (b x) = (-1:ℂ) • b x
  b1 : ∀ x, opN (b x) ≤ 1
  cm : ∀ q, opN (brk (bp b q)ᴴ (bp b q)) ≤ 2 / Nn L

section W
variable {L : ℕ} [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] [S : Sys L n]
def Hs (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [S : Sys L n] : Matrix n n ℂ := S.H
def bs (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [S : Sys L n] : Site L → Matrix n n ℂ := S.b
lemma Hs_h : Herm (Hs L n) := S.hh
/-- `X` has momentum character `q` -/
def Mom (q : Site L) (X : Matrix n n ℂ) : Prop := ∀ a, S.U a * X * (S.U a)ᴴ = conj (chi q a) • X
/-- `X` changes the charge by `k` -/
def Chg (L : ℕ) [NeZero L] {n : Type} [Fintype n] [DecidableEq n] [S : Sys L n] (k : ℤ) (X : Matrix n n ℂ) : Prop := brk S.N X = (k:ℂ) • X
lemma U_mul (a : Site L) (X Y : Matrix n n ℂ) : S.U a * (X * Y) * (S.U a)ᴴ = (S.U a * X * (S.U a)ᴴ) * (S.U a * Y * (S.U a)ᴴ) := by
  calc _ = S.U a * X * 1 * Y * (S.U a)ᴴ := by rw [mul_one]; simp only [mul_assoc]
    _ = _ := by rw [← S.u2 a]; simp only [mul_assoc]
lemma Mom.mul {q q' : Site L} {X Y : Matrix n n ℂ} (h : Mom q X) (h' : Mom q' Y) : Mom (q + q') (X * Y) := fun a => by
  rw [U_mul, h, h', smul_mul_smul_comm, ← map_mul, ← chi_add']
lemma Mom.star {q : Site L} {X : Matrix n n ℂ} (h : Mom q X) : Mom (-q) Xᴴ := fun a => by
  have := congrArg conjTranspose (h a); rw [conjTranspose_smul, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
  rw [chi_negl, mul_assoc]; exact this
lemma Mom.smul {q : Site L} {X : Matrix n n ℂ} (h : Mom q X) (z : ℂ) : Mom q (z • X) := fun a => by
  rw [mul_smul_comm, smul_mul_assoc, h, smul_comm]
lemma Mom.sub {q : Site L} {X Y : Matrix n n ℂ} (h : Mom q X) (h' : Mom q Y) : Mom q (X - Y) := fun a => by
  rw [mul_sub, sub_mul, h, h', smul_sub]
lemma Mom.tr {q : Site L} {X : Matrix n n ℂ} (h : Mom q X) (hq : q ≠ 0) : X.trace = 0 := by
  by_contra hne
  refine hq (chi_sep fun a => ?_)
  have := congrArg Matrix.trace (h a); rw [trace_mul_comm, ← mul_assoc, S.u2, one_mul, trace_smul, smul_eq_mul] at this
  have : conj (chi q a) = 1 := by
    have t : (conj (chi q a) - 1) * X.trace = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
    rcases mul_eq_zero.mp t with t | t
    · exact sub_eq_zero.mp t
    · exact absurd t hne
  have := congrArg conj this; rw [Complex.conj_conj, map_one] at this
  rw [this, chi_symm, chi_zero]
lemma Chg.mul {k k' : ℤ} {X Y : Matrix n n ℂ} (h : Chg L k X) (h' : Chg L k' Y) : Chg L (k + k') (X * Y) := by
  unfold Chg at *; rw [brk_mul', h, h', smul_mul_assoc, mul_smul_comm, ← add_smul]; push_cast; rfl
lemma Chg.star {k : ℤ} {X : Matrix n n ℂ} (h : Chg L k X) : Chg L (-k) Xᴴ := by
  unfold Chg at *; have := congrArg conjTranspose h
  unfold brk at *; rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, show (S.N)ᴴ = S.N from S.Nh, conjTranspose_smul] at this
  rw [← neg_sub, this, ← neg_smul]; congr 1; simp
lemma Chg.smul {k : ℤ} {X : Matrix n n ℂ} (h : Chg L k X) (z : ℂ) : Chg L k (z • X) := by unfold Chg at *; rw [brk_smul', h, smul_comm]
lemma Chg.sub {k : ℤ} {X Y : Matrix n n ℂ} (h : Chg L k X) (h' : Chg L k Y) : Chg L k (X - Y) := by
  unfold Chg at *; rw [smul_sub, ← h, ← h']; unfold brk; rw [mul_sub, sub_mul]; abel
lemma Chg.sum {ι : Type*} (s : Finset ι) {k : ℤ} {X : ι → Matrix n n ℂ} (h : ∀ i, Chg L k (X i)) : Chg L k (∑ i ∈ s, X i) := by
  unfold Chg at *; rw [brk_sumr, Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => h i
lemma Chg.tr {k : ℤ} {X : Matrix n n ℂ} (h : Chg L k X) (hk : k ≠ 0) : X.trace = 0 := by
  have := congrArg Matrix.trace h; unfold brk at this
  rw [trace_sub, trace_mul_comm, sub_self, trace_smul, smul_eq_mul] at this
  rcases mul_eq_zero.mp this.symm with t | t
  · exact absurd (by exact_mod_cast t) hk
  · exact t
lemma chg0 {X : Matrix n n ℂ} : Chg L 0 X ↔ S.N * X = X * S.N := by unfold Chg brk; rw [Int.cast_zero, zero_smul, sub_eq_zero]
lemma four_mom (q : Site L) (F : Site L → Matrix n n ℂ) (h : ∀ a x, S.U a * F x * (S.U a)ᴴ = F (x - a)) : Mom q (((Nn L)⁻¹ : ℂ) • ∑ x, conj (chi q x) • F x) := by
  refine Mom.smul (fun a => ?_) _
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight a)]
  refine Finset.sum_congr rfl fun x _ => ?_
  show S.U a * conj (chi q (x + a)) • (F (x + a)) * (S.U a)ᴴ = _
  rw [mul_smul_comm, smul_mul_assoc, h, add_sub_cancel_right, chi_add, map_mul, smul_smul, mul_comm]
lemma bp_mom (q : Site L) : Mom q (bp (bs L n) q) := four_mom q _ S.Ub
lemma bp_chg (q : Site L) : Chg L (-1) (bp (bs L n) q) := (Chg.sum _ fun x => Chg.smul (by unfold Chg; rw [show bs L n x = S.b x from rfl, S.Nb]; norm_num) _).smul _
lemma mom0_iff {X : Matrix n n ℂ} : Mom (0 : Site L) X ↔ ∀ a, S.U a * X * (S.U a)ᴴ = X := by
  unfold Mom; refine forall_congr' fun a => ?_
  rw [chi_symm, chi_zero, map_one, one_smul]
lemma mom0_c {X : Matrix n n ℂ} : Mom (0 : Site L) X ↔ ∀ a, S.U a * X = X * S.U a := by
  rw [mom0_iff]; refine forall_congr' fun a => ⟨fun h => ?_, fun h => by rw [h, mul_assoc, S.u1, mul_one]⟩
  calc S.U a * X = S.U a * X * ((S.U a)ᴴ * S.U a) := by rw [S.u2, mul_one]
    _ = S.U a * X * (S.U a)ᴴ * S.U a := by simp only [mul_assoc]
    _ = _ := by rw [h]
lemma Hs_mom : Mom (0 : Site L) (Hs L n) := mom0_iff.mpr S.UH
lemma Hs_chg : Chg L 0 (Hs L n) := chg0.mpr S.NH
lemma fcal_mom {X : Matrix n n ℂ} (hX : Herm X) (h : Mom (0 : Site L) X) (f : ℝ → ℂ) : Mom (0 : Site L) (HI.fcal X f) := mom0_c.mpr fun a => (fcal_comm hX f (mom0_c.mp h a).symm).symm
lemma fcal_chg {X : Matrix n n ℂ} (hX : Herm X) (h : Chg L 0 X) (f : ℝ → ℂ) : Chg L 0 (HI.fcal X f) := chg0.mpr (fcal_comm hX f (chg0.mp h).symm).symm
/-- `g(P)` -/
def gP (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Sys L n] (g : ℝ → ℝ) : Matrix n n ℂ := HI.fcal (Pop (bs L n)) fun t => (g t : ℂ)
lemma gP_fn (g : ℝ → ℝ) : gP L n g = fnP (bp (bs L n) 0) g := rfl
lemma Pop_h : Herm (Pop (bs L n)) := P_he (bp (bs L n) 0)
lemma Pop_mom : Mom (0 : Site L) (Pop (bs L n)) := by
  have := (bp_mom (L := L) (n := n) 0).star.mul (bp_mom 0); rw [neg_zero, zero_add] at this; exact this
lemma Pop_chg : Chg L 0 (Pop (bs L n)) := by
  have := (bp_chg (L := L) (n := n) 0).star.mul (bp_chg 0); rw [neg_neg, add_neg_cancel] at this; exact this
lemma gP_mom (g : ℝ → ℝ) : Mom (0 : Site L) (gP L n g) := fcal_mom Pop_h Pop_mom _
lemma gP_chg (g : ℝ → ℝ) : Chg L 0 (gP L n g) := fcal_chg Pop_h Pop_chg _
lemma rG_mom (β : ℝ) : Mom (0 : Site L) (rG β (Hs L n)) := (fcal_mom Hs_h Hs_mom _).smul _
lemma rG_chg (β : ℝ) : Chg L 0 (rG β (Hs L n)) := (fcal_chg Hs_h Hs_chg _).smul _
/-- different characters are orthogonal -/
lemma ex_mom {ρ X : Matrix n n ℂ} {q : Site L} (hρ : Mom (0 : Site L) ρ) (h : Mom q X) (hq : q ≠ 0) : ex ρ X = 0 := by
  unfold ex; exact (hρ.mul h).tr (by rwa [zero_add])
lemma ex_chg {ρ X : Matrix n n ℂ} {k : ℤ} (hρ : Chg L 0 ρ) (h : Chg L k X) (hk : k ≠ 0) : ex ρ X = 0 := by
  unfold ex; exact (hρ.mul h).tr (by rwa [zero_add])
lemma bp_le (q : Site L) : opN (bp (bs L n) q) ≤ 1 := by
  refine (opN_smul' _ _).trans ?_
  rw [nNi, inv_mul_le_iff₀ Nn_pos, mul_one]
  refine (opN_sum _ _).trans ((Finset.sum_le_sum fun x _ => (opN_smul' _ _).trans (mul_le_one₀ (by rw [RCLike.norm_conj, chi_n1]) (opN_nonneg _) (S.b1 x))).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, card_N, mul_one]
lemma bp_cm (q : Site L) : opN (brk (bp (bs L n) q)ᴴ (bp (bs L n) q)) ≤ 2 / Nn L := S.cm q

/-- `1`, `b_q†`, `b_q` -/
def Af (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Sys L n] : Pm.Ix L → Matrix n n ℂ
  | none => 1
  | some (q, true) => (bp (bs L n) q)ᴴ
  | some (q, false) => bp (bs L n) q
def Af' (L : ℕ) [NeZero L] (n : Type) [Fintype n] [DecidableEq n] [Sys L n] : Pm.Ix L → Matrix n n ℂ
  | none => 1
  | some (q, true) => bp (bs L n) q
  | some (q, false) => (bp (bs L n) q)ᴴ
lemma one_chg : Chg L 0 (1 : Matrix n n ℂ) := chg0.mpr (by rw [mul_one, one_mul])
lemma one_mom : Mom (0 : Site L) (1 : Matrix n n ℂ) := mom0_iff.mpr fun a => by rw [mul_one]; exact Sys.u1 a
lemma Af_chg : ∀ i, Chg L (chI i) (Af L n i)
  | none => one_chg
  | some (q, true) => by have := (bp_chg (L := L) (n := n) q).star; rwa [neg_neg] at this
  | some (q, false) => bp_chg q
lemma Af_mom : ∀ i, Mom (moI i) (Af L n i)
  | none => one_mom
  | some (q, true) => (bp_mom q).star
  | some (q, false) => bp_mom q
variable {β : ℝ}
lemma gib_ch {X : Matrix n n ℂ} {k : ℤ} {q : Site L} (h : Chg L k X) (h' : Mom q X) (hk : k ≠ 0 ∨ q ≠ 0) : HI.gib β (Hs L n) X = 0 := by
  rw [gib_rG]; rcases hk with hk | hk
  · exact ex_chg (rG_chg β) h hk
  · exact ex_mom (rG_mom β) h' hk
lemma brkH_chg {X : Matrix n n ℂ} {k : ℤ} (h : Chg L k X) : Chg L k (brk (Hs L n) X) := by
  have a := Hs_chg.mul h; have b := h.mul Hs_chg; rw [zero_add] at a; rw [add_zero] at b; exact a.sub b
lemma brkH_mom {X : Matrix n n ℂ} {q : Site L} (h : Mom q X) : Mom q (brk (Hs L n) X) := by
  have a := Hs_mom.mul h; have b := h.mul Hs_mom; rw [zero_add] at a; rw [add_zero] at b; exact a.sub b
lemma orthI {X Y : Matrix n n ℂ} {i j : Pm.Ix L} (hX : Chg L (chI i) X) (hX' : Mom (moI i) X) (hY : Chg L (chI j) Y) (hY' : Mom (moI j) Y) (hij : i ≠ j) : HI.gib β (Hs L n) (Xᴴ * Y) = 0 := by
  refine gib_ch (hX.star.mul hY) (hX'.star.mul hY') ?_
  by_contra hc; push_neg at hc
  exact hij (char_inj (by omega) (neg_add_eq_zero.mp hc.2))
lemma gib_re (X : Matrix n n ℂ) : HI.gib β (Hs L n) (Xᴴ * X) = (dG β (Hs L n) X : ℂ) := by
  have im : (HI.gib β (Hs L n) (Xᴴ * X)).im = 0 := by
    rw [gib_rG]; exact ex_real (rG_state Hs_h β).herm (by unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose])
  exact Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im]; exact im)
lemma dG_nn (X : Matrix n n ℂ) : 0 ≤ dG β (Hs L n) X := by unfold dG; rw [gib_rG]; exact ex_sq_nn (rG_state Hs_h β) X
lemma opN_b (q : Site L) : opN (bp (bs L n) q) ≤ 1 := bp_le q
lemma opN_bs (q : Site L) : opN (bp (bs L n) q)ᴴ ≤ 1 := (opN_star_le _).trans (bp_le q)
lemma Af_le : ∀ i, opN (Af L n i) ≤ 1
  | none => opN_one
  | some (q, true) => opN_bs q
  | some (q, false) => opN_b q
lemma Af_le' : ∀ i, opN (Af' L n i) ≤ 1
  | none => opN_one
  | some (q, true) => opN_b q
  | some (q, false) => opN_bs q
lemma J_fam (j : Bool) : Jj (bs L n) j = fam (Af L n) (Af' L n) (cJ j) := by
  rw [I6]; unfold fam; rw [sumI]
  simp only [cJ, Af, Af', zero_smul, zero_add]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold TO; rw [smul_smul, smul_add]; congr 2 <;> (push_cast; ring)
variable (g : Matrix n n ℂ) (hg : Chg L 0 g) (hm : Mom (0 : Site L) g)
def Xg (i : Pm.Ix L) : Matrix n n ℂ := Af L n i * g
def Yg (i : Pm.Ix L) : Matrix n n ℂ := Af' L n i * g
lemma Xg_none : Xg g (none : Pm.Ix L) = g := one_mul g
lemma Yg_none : Yg g (none : Pm.Ix L) = g := one_mul g
lemma fam_mul (c : Pm.Ix L → ℂ) : fam (Af L n) (Af' L n) c * (g ⊗ₖ g) = fam (Xg g) (Yg g) c := by
  unfold fam; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, ← mul_kronecker_mul]; rfl
lemma fam_split (W : Finset (Site L)) (l : ℝ) : fam (Xg g) (Yg g) (cG W l) = (g ⊗ₖ g) + (l:ℂ) • fam (Xg (L := L) g) (Yg g) (Pm.cV W) := by
  unfold fam; rw [Fintype.sum_option, Fintype.sum_option, Xg_none, Yg_none]; simp only [cG, Pm.cV, one_smul, zero_smul, zero_add]
  rw [Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1; split_ifs <;> simp
include hg hm
lemma Xg_c (i : Pm.Ix L) : Chg L (chI i) (Xg g i) := by have := (Af_chg i).mul hg; rwa [add_zero] at this
lemma Xg_m (i : Pm.Ix L) : Mom (moI i) (Xg g i) := by have := (Af_mom i).mul hm; rwa [add_zero] at this
lemma oX : ∀ i j : Pm.Ix L, i ≠ j → HI.gib β (Hs L n) ((Xg g i)ᴴ * Xg g j) = 0 := fun i j h => orthI (Xg_c g hg hm i) (Xg_m g hg hm i) (Xg_c g hg hm j) (Xg_m g hg hm j) h
lemma oX' : ∀ i j : Pm.Ix L, i ≠ j → HI.gib β (Hs L n) ((Xg g i)ᴴ * brk (Hs L n) (Xg g j)) = 0 := fun i j h => orthI (Xg_c g hg hm i) (Xg_m g hg hm i) (brkH_chg (Xg_c g hg hm j)) (brkH_mom (Xg_m g hg hm j)) h
/-- `d(G)` -/
lemma dG_G (W : Finset (Site L)) (l : ℝ) : dG β (two (Hs L n)) (fam (Xg g) (Yg g) (cG W l)) =
    dG β (Hs L n) g ^ 2 + l^2 * ∑ q ∈ W, 2 * (dG β (Hs L n) (bp (bs L n) q * g) * dG β (Hs L n) ((bp (bs L n) q)ᴴ * g)) := by
  unfold dG; rw [fam_ip Hs_h (oX g hg hm), sumI]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Site L => q ∈ W)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun q => q ∉ W) (fun q hq => by simp [cG, (Finset.mem_filter.mp hq).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have t : ∀ q ∈ W, (conj (cG W l (some (q, true))) * cG W l (some (q, true)) * (HI.gib β (Hs L n) ((Xg g (some (q, true)))ᴴ * Xg g (some (q, true))) * HI.gib β (Hs L n) ((Yg g (some (q, true)))ᴴ * Yg g (some (q, true)))) +
      conj (cG W l (some (q, false))) * cG W l (some (q, false)) * (HI.gib β (Hs L n) ((Xg g (some (q, false)))ᴴ * Xg g (some (q, false))) * HI.gib β (Hs L n) ((Yg g (some (q, false)))ᴴ * Yg g (some (q, false))))) =
      ((l^2 * (2 * (dG β (Hs L n) (bp (bs L n) q * g) * dG β (Hs L n) ((bp (bs L n) q)ᴴ * g))) : ℝ) : ℂ) := fun q hq => by
    simp only [cG, if_pos hq, Complex.conj_ofReal]
    rw [gib_re, gib_re, gib_re, gib_re]; unfold Xg Yg Af Af'; push_cast; ring
  rw [Finset.sum_congr rfl t, ← Complex.ofReal_sum, Xg_none, Yg_none, gib_re, ← Finset.mul_sum]
  simp only [cG, map_one, mul_one, one_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]; unfold dG; simp only [Complex.ofReal_re]; ring
/-- `E(G)` -/
lemma EG_G (W : Finset (Site L)) (l : ℝ) : EG β (two (Hs L n)) (fam (Xg g) (Yg g) (cG W l)) =
    2 * (dG β (Hs L n) g * EG β (Hs L n) g) + l^2 * ∑ q ∈ W, 2 * (EG β (Hs L n) ((bp (bs L n) q)ᴴ * g) * dG β (Hs L n) (bp (bs L n) q * g) + dG β (Hs L n) ((bp (bs L n) q)ᴴ * g) * EG β (Hs L n) (bp (bs L n) q * g)) := by
  have E := fam_E (β := β) (Y := Yg g) Hs_h (oX g hg hm) (oX' g hg hm) (cG W l)
  show (HI.gib β (two (Hs L n)) ((fam (Xg g) (Yg g) (cG W l))ᴴ * brk (two (Hs L n)) (fam (Xg g) (Yg g) (cG W l)))).re = _
  rw [E, sumI]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Site L => q ∈ W)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun q => q ∉ W) (fun q hq => by simp [cG, (Finset.mem_filter.mp hq).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have r : ∀ (z w : ℂ) (a b : ℝ), (z * a + b * w).re = z.re * a + b * w.re := fun z w a b => by simp
  rw [Complex.add_re, Complex.re_sum, Finset.mul_sum]
  congr 1
  · rw [Xg_none, Yg_none, gib_re]; simp only [cG, map_one, mul_one, one_mul]; rw [r]; unfold EG brk; ring
  · refine Finset.sum_congr rfl fun q hq => ?_
    simp only [cG, if_pos hq, Complex.conj_ofReal]
    rw [gib_re, gib_re, gib_re, gib_re, ← mul_add, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.add_re, r, r]
    unfold Xg Yg Af Af' EG brk; ring
/-- the cross term -/
lemma J_G (W : Finset (Site L)) (l : ℝ) (j : Bool) : (HI.gib β (two (Hs L n)) ((fam (Xg g) (Yg g) (cG W l))ᴴ * Jj (bs L n) j * fam (Xg g) (Yg g) (cG W l))).re =
    -(l * ∑ q ∈ W, 8 * Nn L * Real.sin (pj q j) * (dG β (Hs L n) (bp (bs L n) q * g) * dG β (Hs L n) ((bp (bs L n) q)ᴴ * g))) := by
  set K := two (Hs L n) with hK
  have hKh : Herm K := two_he Hs_h
  set R := g ⊗ₖ g with hR
  set V := fam (Xg (L := L) g) (Yg g) (Pm.cV W) with hV
  have hJ : (Jj (bs L n) j)ᴴ = Jj (bs L n) j := Jj_herm _ j
  have JR : Jj (bs L n) j * R = fam (Xg g) (Yg g) (cJ j : Pm.Ix L → ℂ) := by rw [J_fam, fam_mul]
  have R0 : R = fam (Xg g) (Yg g) (cG W 0) := by rw [fam_split, Complex.ofReal_zero, zero_smul, add_zero]
  have t1 : HI.gib β K (Rᴴ * (Jj (bs L n) j * R)) = 0 := by
    rw [JR, R0, hK, fam_ip Hs_h (oX g hg hm), sumI]
    simp [cG, cJ]
  have t2 : HI.gib β K (Vᴴ * (Jj (bs L n) j * R)) = ((-(∑ q ∈ W, 4 * Nn L * Real.sin (pj q j) * (dG β (Hs L n) (bp (bs L n) q * g) * dG β (Hs L n) ((bp (bs L n) q)ᴴ * g))) : ℝ) : ℂ) := by
    rw [JR, hV, hK, fam_ip Hs_h (oX g hg hm), sumI]
    simp only [Pm.cV, cJ, map_zero, zero_mul, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Site L => q ∈ W)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun q => q ∉ W) (fun q hq => by simp [(Finset.mem_filter.mp hq).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [if_pos hq, map_one, one_mul]
    rw [gib_re, gib_re, gib_re, gib_re]; unfold Xg Yg Af Af'; push_cast; ring
  have t3 : HI.gib β K (Rᴴ * Jj (bs L n) j * V) = conj (HI.gib β K (Vᴴ * (Jj (bs L n) j * R))) := by
    rw [gib_rG, gib_rG, ← ex_star' (rG_state hKh β).herm]; congr 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ]
  have t4 : HI.gib β K (Vᴴ * Jj (bs L n) j * V) = 0 := by
    rw [mul_assoc, J_fam, hV]; unfold fam
    rw [conjTranspose_sum, Finset.sum_mul, gib_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, gib_sum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, gib_sum]; refine Finset.sum_eq_zero fun m _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, gib_smul', conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hK, gib_two Hs_h]
    have c := (Xg_c g hg hm i).star.mul ((Af_chg k).mul (Xg_c g hg hm m))
    by_cases hz : -chI i + (chI k + chI m) = 0
    · match i, k, m with
      | none, _, _ => simp [Pm.cV]
      | _, none, _ => simp [cJ]
      | _, _, none => simp [Pm.cV]
      | some (_, a), some (_, b), some (_, d) => exfalso; revert hz; cases a <;> cases b <;> cases d <;> simp [chI]
    · rw [gib_rG, ex_chg (rG_chg β) c hz, zero_mul, mul_zero]
  have e : (R + (l:ℂ) • V)ᴴ * Jj (bs L n) j * (R + (l:ℂ) • V) = Rᴴ * (Jj (bs L n) j * R) + (l:ℂ) • (Rᴴ * Jj (bs L n) j * V) + (l:ℂ) • (Vᴴ * (Jj (bs L n) j * R)) + (l:ℂ) • (l:ℂ) • (Vᴴ * Jj (bs L n) j * V) := by
    rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, add_mul, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]; abel
  rw [fam_split, e, gib_add', gib_add', gib_add', gib_smul', gib_smul', gib_smul', gib_smul', t1, t3, t4, t2]
  rw [Complex.conj_ofReal, mul_zero, mul_zero, add_zero, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Finset.mul_sum, mul_neg, Finset.mul_sum, ← two_mul, mul_neg, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun q _ => by ring
end W
end FH.HX.Pe
#print axioms FH.HX.Pe.J_G
#print axioms FH.HX.Pe.EG_G
#print axioms FH.HX.Pe.dG_G
