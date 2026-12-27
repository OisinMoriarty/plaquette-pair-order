/-
FH.HX_TF: Steps 4 and 5 of Proposition H.15 for the pure model: one wedge of momenta (`wedge_core`).
-/
import FH.HX_TE

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pm
open FH.HI FH.HR FH.HX

section W
variable {L : ℕ} [NeZero L]
abbrev Ix (L : ℕ) := Option (Site L × Bool)
/-- `1`, `b_q†`, `b_q` -/
def Af (L : ℕ) [NeZero L] : Ix L → SOp L
  | none => 1
  | some (q, true) => (bp (bS L) q)ᴴ
  | some (q, false) => bp (bS L) q
def Af' (L : ℕ) [NeZero L] : Ix L → SOp L
  | none => 1
  | some (q, true) => bp (bS L) q
  | some (q, false) => (bp (bS L) q)ᴴ
def chI : Ix L → ℤ
  | none => 0
  | some (_, true) => 1
  | some (_, false) => -1
def moI : Ix L → Site L
  | none => 0
  | some (q, true) => -q
  | some (q, false) => q
lemma one_chg : Chg 0 (1 : SOp L) := chg0.mpr (by rw [mul_one, one_mul])
lemma one_mom : Mom 0 (1 : SOp L) := mom0_iff.mpr fun a => submatrix_one_equiv _
lemma Af_chg : ∀ i, Chg (chI i) (Af L i)
  | none => one_chg
  | some (q, true) => by have := (bp_chg (L := L) q).star; rwa [neg_neg] at this
  | some (q, false) => bp_chg q
lemma Af_mom : ∀ i, Mom (moI i) (Af L i)
  | none => one_mom
  | some (q, true) => (bp_mom q).star
  | some (q, false) => bp_mom q
lemma char_inj {i j : Ix L} (h : chI i = chI j) (h' : moI i = moI j) : i = j := by
  match i, j with
  | none, none => rfl
  | none, some (q, true) => simp [chI] at h
  | none, some (q, false) => simp [chI] at h
  | some (q, true), none => simp [chI] at h
  | some (q, false), none => simp [chI] at h
  | some (q, true), some (q', false) => norm_num [chI] at h
  | some (q, false), some (q', true) => norm_num [chI] at h
  | some (q, true), some (q', true) => simp only [moI, neg_inj] at h'; rw [h']
  | some (q, false), some (q', false) => simp only [moI] at h'; rw [h']
variable {β μ : ℝ}
lemma gib_ch {X : SOp L} {k : ℤ} {q : Site L} (h : Chg k X) (h' : Mom q X) (hk : k ≠ 0 ∨ q ≠ 0) : HI.gib β (Hm L μ) X = 0 := by
  rw [gib_rG]; rcases hk with hk | hk
  · exact ex_chg (rG_chg β μ) h hk
  · exact ex_mom (rG_mom β μ) h' hk
lemma brkH_chg {X : SOp L} {k : ℤ} (h : Chg k X) : Chg k (brk (Hm L μ) X) := by
  have a := (Hm_chg μ).mul h; have b := h.mul (Hm_chg (L := L) μ); rw [zero_add] at a; rw [add_zero] at b; exact a.sub b
lemma brkH_mom {X : SOp L} {q : Site L} (h : Mom q X) : Mom q (brk (Hm L μ) X) := by
  have a := (Hm_mom μ).mul h; have b := h.mul (Hm_mom (L := L) μ); rw [zero_add] at a; rw [add_zero] at b; exact a.sub b
lemma orthI {X Y : SOp L} {i j : Ix L} (hX : Chg (chI i) X) (hX' : Mom (moI i) X) (hY : Chg (chI j) Y) (hY' : Mom (moI j) Y) (hij : i ≠ j) : HI.gib β (Hm L μ) (Xᴴ * Y) = 0 := by
  refine gib_ch (hX.star.mul hY) (hX'.star.mul hY') ?_
  by_contra hc; push_neg at hc
  exact hij (char_inj (by omega) (neg_add_eq_zero.mp hc.2))
lemma gib_re (X : SOp L) : HI.gib β (Hm L μ) (Xᴴ * X) = (dG β (Hm L μ) X : ℂ) := by
  have im : (HI.gib β (Hm L μ) (Xᴴ * X)).im = 0 := by
    rw [gib_rG]; exact ex_real (rG_state (Hm_h μ) β).herm (by unfold Herm; rw [conjTranspose_mul, conjTranspose_conjTranspose])
  exact Complex.ext (by rw [Complex.ofReal_re]; rfl) (by rw [Complex.ofReal_im]; exact im)
lemma dG_nn (X : SOp L) : 0 ≤ dG β (Hm L μ) X := by unfold dG; rw [gib_rG]; exact ex_sq_nn (rG_state (Hm_h μ) β) X
/-- sums over the labels -/
lemma sumI {A : Type*} [AddCommMonoid A] (F : Ix L → A) : ∑ i, F i = F none + ∑ q : Site L, (F (some (q, true)) + F (some (q, false))) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]; congr 1; exact Finset.sum_congr rfl fun q _ => by rw [Fintype.sum_bool]
lemma opN_b (q : Site L) : opN (bp (bS L) q) ≤ 1 := instP.le _ (bp_NP q)
lemma opN_bs (q : Site L) : opN (bp (bS L) q)ᴴ ≤ 1 := instP.le _ (bps_NP q)
lemma Af_le : ∀ i, opN (Af L i) ≤ 1
  | none => opN_one
  | some (q, true) => opN_bs q
  | some (q, false) => opN_b q
lemma Af_le' : ∀ i, opN (Af' L i) ≤ 1
  | none => opN_one
  | some (q, true) => opN_b q
  | some (q, false) => opN_bs q
/-- coefficients of `G` -/
def cG (W : Finset (Site L)) (l : ℝ) : Ix L → ℂ
  | none => 1
  | some (q, _) => if q ∈ W then (l:ℂ) else 0
def cV (W : Finset (Site L)) : Ix L → ℂ
  | none => 0
  | some (q, _) => if q ∈ W then 1 else 0
def cJ (j : Bool) : Ix L → ℂ
  | none => 0
  | some (q, _) => ((-(2 * Nn L) * Real.sin (pj q j) : ℝ):ℂ)
lemma J_fam (j : Bool) : Jj (bS L) j = fam (Af L) (Af' L) (cJ j) := by
  rw [I6]; unfold fam; rw [sumI]
  simp only [cJ, Af, Af', zero_smul, zero_add]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold TO; rw [smul_smul, smul_add]; congr 2 <;> (push_cast; ring)
variable (g : SOp L) (hg : Chg 0 g) (hm : Mom 0 g)
def Xg (i : Ix L) : SOp L := Af L i * g
def Yg (i : Ix L) : SOp L := Af' L i * g
lemma Xg_none : Xg g none = g := one_mul g
lemma Yg_none : Yg g none = g := one_mul g
lemma fam_mul (c : Ix L → ℂ) : fam (Af L) (Af' L) c * (g ⊗ₖ g) = fam (Xg g) (Yg g) c := by
  unfold fam; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, ← mul_kronecker_mul]; rfl
lemma fam_split (W : Finset (Site L)) (l : ℝ) : fam (Xg g) (Yg g) (cG W l) = (g ⊗ₖ g) + (l:ℂ) • fam (Xg g) (Yg g) (cV W) := by
  unfold fam; rw [Fintype.sum_option, Fintype.sum_option, Xg_none, Yg_none]; simp only [cG, cV, one_smul, zero_smul, zero_add]
  rw [Finset.smul_sum]; congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]; congr 1; split_ifs <;> simp
include hg hm
lemma Xg_c (i : Ix L) : Chg (chI i) (Xg g i) := by have := (Af_chg i).mul hg; rwa [add_zero] at this
lemma Xg_m (i : Ix L) : Mom (moI i) (Xg g i) := by have := (Af_mom i).mul hm; rwa [add_zero] at this
lemma oX : ∀ i j, i ≠ j → HI.gib β (Hm L μ) ((Xg g i)ᴴ * Xg g j) = 0 := fun i j h => orthI (Xg_c g hg hm i) (Xg_m g hg hm i) (Xg_c g hg hm j) (Xg_m g hg hm j) h
lemma oX' : ∀ i j, i ≠ j → HI.gib β (Hm L μ) ((Xg g i)ᴴ * brk (Hm L μ) (Xg g j)) = 0 := fun i j h => orthI (Xg_c g hg hm i) (Xg_m g hg hm i) (brkH_chg (Xg_c g hg hm j)) (brkH_mom (Xg_m g hg hm j)) h
/-- `d(G)` -/
lemma dG_G (W : Finset (Site L)) (l : ℝ) : dG β (two (Hm L μ)) (fam (Xg g) (Yg g) (cG W l)) =
    dG β (Hm L μ) g ^ 2 + l^2 * ∑ q ∈ W, 2 * (dG β (Hm L μ) (bp (bS L) q * g) * dG β (Hm L μ) ((bp (bS L) q)ᴴ * g)) := by
  unfold dG; rw [fam_ip (Hm_h μ) (oX g hg hm), sumI]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Site L => q ∈ W)]
  rw [Finset.sum_eq_zero (s := Finset.univ.filter fun q => q ∉ W) (fun q hq => by simp [cG, (Finset.mem_filter.mp hq).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have t : ∀ q ∈ W, (conj (cG W l (some (q, true))) * cG W l (some (q, true)) * (HI.gib β (Hm L μ) ((Xg g (some (q, true)))ᴴ * Xg g (some (q, true))) * HI.gib β (Hm L μ) ((Yg g (some (q, true)))ᴴ * Yg g (some (q, true)))) +
      conj (cG W l (some (q, false))) * cG W l (some (q, false)) * (HI.gib β (Hm L μ) ((Xg g (some (q, false)))ᴴ * Xg g (some (q, false))) * HI.gib β (Hm L μ) ((Yg g (some (q, false)))ᴴ * Yg g (some (q, false))))) =
      ((l^2 * (2 * (dG β (Hm L μ) (bp (bS L) q * g) * dG β (Hm L μ) ((bp (bS L) q)ᴴ * g))) : ℝ) : ℂ) := fun q hq => by
    simp only [cG, if_pos hq, Complex.conj_ofReal]
    rw [gib_re, gib_re, gib_re, gib_re]; unfold Xg Yg Af Af'; push_cast; ring
  rw [Finset.sum_congr rfl t, ← Complex.ofReal_sum, Xg_none, Yg_none, gib_re, ← Finset.mul_sum]
  simp only [cG, map_one, mul_one, one_mul]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]; unfold dG; simp only [Complex.ofReal_re]; ring
/-- `E(G)` -/
lemma EG_G (W : Finset (Site L)) (l : ℝ) : EG β (two (Hm L μ)) (fam (Xg g) (Yg g) (cG W l)) =
    2 * (dG β (Hm L μ) g * EG β (Hm L μ) g) + l^2 * ∑ q ∈ W, 2 * (EG β (Hm L μ) ((bp (bS L) q)ᴴ * g) * dG β (Hm L μ) (bp (bS L) q * g) + dG β (Hm L μ) ((bp (bS L) q)ᴴ * g) * EG β (Hm L μ) (bp (bS L) q * g)) := by
  have E := fam_E (β := β) (Y := Yg g) (Hm_h μ) (oX g hg hm) (oX' g hg hm) (cG W l)
  show (HI.gib β (two (Hm L μ)) ((fam (Xg g) (Yg g) (cG W l))ᴴ * brk (two (Hm L μ)) (fam (Xg g) (Yg g) (cG W l)))).re = _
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
lemma J_G (W : Finset (Site L)) (l : ℝ) (j : Bool) : (HI.gib β (two (Hm L μ)) ((fam (Xg g) (Yg g) (cG W l))ᴴ * Jj (bS L) j * fam (Xg g) (Yg g) (cG W l))).re =
    -(l * ∑ q ∈ W, 8 * Nn L * Real.sin (pj q j) * (dG β (Hm L μ) (bp (bS L) q * g) * dG β (Hm L μ) ((bp (bS L) q)ᴴ * g))) := by
  set K := two (Hm L μ) with hK
  have hKh : Herm K := two_he (Hm_h μ)
  set R := g ⊗ₖ g with hR
  set V := fam (Xg g) (Yg g) (cV W) with hV
  have hJ : (Jj (bS L) j)ᴴ = Jj (bS L) j := Jj_herm _ j
  have JR : Jj (bS L) j * R = fam (Xg g) (Yg g) (cJ j) := by rw [J_fam, fam_mul]
  have R0 : R = fam (Xg g) (Yg g) (cG W 0) := by rw [fam_split, Complex.ofReal_zero, zero_smul, add_zero]
  have t1 : HI.gib β K (Rᴴ * (Jj (bS L) j * R)) = 0 := by
    rw [JR, R0, hK, fam_ip (Hm_h μ) (oX g hg hm), sumI]
    simp [cG, cJ]
  have t2 : HI.gib β K (Vᴴ * (Jj (bS L) j * R)) = ((-(∑ q ∈ W, 4 * Nn L * Real.sin (pj q j) * (dG β (Hm L μ) (bp (bS L) q * g) * dG β (Hm L μ) ((bp (bS L) q)ᴴ * g))) : ℝ) : ℂ) := by
    rw [JR, hV, hK, fam_ip (Hm_h μ) (oX g hg hm), sumI]
    simp only [cV, cJ, map_zero, zero_mul, zero_add]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun q : Site L => q ∈ W)]
    rw [Finset.sum_eq_zero (s := Finset.univ.filter fun q => q ∉ W) (fun q hq => by simp [(Finset.mem_filter.mp hq).2]), add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_neg_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [if_pos hq, map_one, one_mul]
    rw [gib_re, gib_re, gib_re, gib_re]; unfold Xg Yg Af Af'; push_cast; ring
  have t3 : HI.gib β K (Rᴴ * Jj (bS L) j * V) = conj (HI.gib β K (Vᴴ * (Jj (bS L) j * R))) := by
    rw [gib_rG, gib_rG, ← ex_star' (rG_state hKh β).herm]; congr 1
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hJ]
  have t4 : HI.gib β K (Vᴴ * Jj (bS L) j * V) = 0 := by
    rw [mul_assoc, J_fam, hV]; unfold fam
    rw [conjTranspose_sum, Finset.sum_mul, gib_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum, gib_sum]; refine Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, gib_sum]; refine Finset.sum_eq_zero fun m _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, smul_mul_smul_comm, gib_smul', conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, hK, gib_two (Hm_h μ)]
    have c := (Xg_c g hg hm i).star.mul ((Af_chg k).mul (Xg_c g hg hm m))
    by_cases hz : -chI i + (chI k + chI m) = 0
    · match i, k, m with
      | none, _, _ => simp [cV]
      | _, none, _ => simp [cJ]
      | _, _, none => simp [cV]
      | some (_, a), some (_, b), some (_, d) => exfalso; revert hz; cases a <;> cases b <;> cases d <;> simp [chI]
    · rw [gib_rG, ex_chg (rG_chg β μ) c hz, zero_mul, mul_zero]
  have e : (R + (l:ℂ) • V)ᴴ * Jj (bS L) j * (R + (l:ℂ) • V) = Rᴴ * (Jj (bS L) j * R) + (l:ℂ) • (Rᴴ * Jj (bS L) j * V) + (l:ℂ) • (Vᴴ * (Jj (bS L) j * R)) + (l:ℂ) • (l:ℂ) • (Vᴴ * Jj (bS L) j * V) := by
    rw [conjTranspose_add, conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, add_mul, add_mul, mul_add, mul_add]
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, smul_smul]; abel
  rw [fam_split, e, gib_add', gib_add', gib_add', gib_smul', gib_smul', gib_smul', gib_smul', t1, t3, t4, t2]
  rw [Complex.conj_ofReal, mul_zero, mul_zero, add_zero, zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, Finset.mul_sum, mul_neg, Finset.mul_sum, ← two_mul, mul_neg, Finset.mul_sum]
  congr 1; exact Finset.sum_congr rfl fun q _ => by ring
end W
end FH.HX.Pm
#print axioms FH.HX.Pm.J_G
#print axioms FH.HX.Pm.EG_G
#print axioms FH.HX.Pm.dG_G
