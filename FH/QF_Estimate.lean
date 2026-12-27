/-
Uniform bounds needed before the field or the phase is chosen (D.13.5, D.14).
All constants depend only on earlier choices. The excluded phases are those
for every possible dyadic cube at once.
-/
import FH.QF_Fill
import FH.QF_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

def Cphase (M : ℝ) := (M+1)^2 * (2*M+1) * 28 * (2 * (2*M))
def Cavoid (M : ℝ) := 28 + M^3 * (2*M+1)
def Ctime (M : ℝ) := 2*M * (2*M)^2 * 5
def Csurf (M : ℝ) := 72 * M^3

theorem phase_num {M N s l cP : ℝ} (M0 : 0 ≤ M) (N0 : 0 ≤ N) (l0 : 0 ≤ l) (s1 : 1 ≤ s) (c1 : 2 ≤ cP)
    (hn : N ≤ 2*M*s) (hl : l ≤ 28 * s^2) (h : Cphase M ≤ s) :
    ((M+1)^2 * (N+1)) * l * (2*(s^6)⁻¹*N) ≤ cP/2 := by
  have s0 : 0 < s := by linarith
  have nx : N+1 ≤ (2*M+1)*s := by linarith
  calc _ ≤ ((M+1)^2 * ((2*M+1)*s)) * (28*s^2) * (2*(s^6)⁻¹*(2*M*s)) := by gcongr
    _ = Cphase M / s^2 := by unfold Cphase; field_simp
    _ ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
    _ ≤ _ := by linarith

theorem times_num {M A n s l : ℝ} (s1 : 1 ≤ s) (l0 : 0 < l)
    (ha : A ≤ Cavoid M * s^2) (hn : n ≤ Ctime M * s^2)
    (h : 4 * (Cavoid M + Ctime M + 1) / l ≤ s) :
    4*(s^6)⁻¹*(A+n+1) ≤ l := by
  have s0 : 0 < s := by linarith
  have e1 : A+n+1 ≤ (Cavoid M + Ctime M + 1)*s^2 := by nlinarith
  calc _ ≤ 4*(s^6)⁻¹*((Cavoid M + Ctime M + 1)*s^2) := by gcongr
    _ = 4*(Cavoid M + Ctime M + 1)/s^4 := by field_simp
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), mul_comm l]
      rw [div_le_iff₀ l0] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ s1 (by norm_num)) l0.le)

variable {Pal : Palette} {P : Params} {Q : Box} {lam : Record} {v : Face → ℝ}
  {k cP a θ : ℝ} {qP m Jm : ℕ} (H : Gn Pal P Q lam v k cP a qP m Jm)
include H
theorem Gn.depth : (2:ℝ)^(Jm + nn' P m) ≤ 2 * 2^Jm * Q.s := by
  have b : 1 ≤ (P.B:ℝ) := by linarith [H.B8]
  have l := H.lv.1.1
  have g : (2:ℝ)^nn' P m ≤ m := le_trans (le_mul_of_one_le_left (by positivity) b) l
  obtain ⟨_,_,_,_,_,_,m4⟩ := H.basic
  rw [pow_add, mul_comm (2:ℝ) (2^Jm), mul_assoc]; gcongr
  exact g.trans m4

theorem Gn.acts {gb : ℝ} (hg : ∀ f, |meanNorm P a Q lam f| ≤ gb)
    (ha : 16 * P.B ^ 2 * gb * a ≤ 1 / 2) (hl : 16 * (P.B:ℝ)^2 * (1 + Real.log Q.s) ≤ Q.s/2) :
    (lam.acts.length:ℝ) ≤ 28 * Q.s^2 := by
  have p : 0 < Q.s := by linarith [H.s0]
  have h1 : ∀ f, |v f| * rQ P Q ^ 2 ≤ 1 := fun f => by
    refine (H.vb hg f).trans ?_
    have : 16 * (P.B:ℝ)^2 * (1 + Real.log Q.s) / Q.s ≤ 1/2 := by rw [div_le_iff₀ p]; linarith
    linarith
  refine (acts_n H.nq.1 rfl H.reg h1).trans ?_
  have := H.jq.2
  gcongr

theorem Gn.bad_volume (hl : (lam.acts.length:ℝ) ≤ 28 * Q.s^2) (h : Cphase (2^Jm) ≤ Q.s) :
    volume (bad Q lam cP m Jm (Jm + nn' P m) (Q.s^6)⁻¹) ≤ ENNReal.ofReal (cP/2) := by
  have cp : 2 ≤ cP := by
    rw [H.cPq]
    have t : (1:ℝ) ≤ qP := by exact_mod_cast H.q0
    norm_num [b₀]; linarith
  refine (bad_m Q lam cP m Jm _ (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  exact phase_num (by positivity) (by positivity) (by positivity) H.s0 cp H.depth hl h

theorem Gn.Avc {I : Finset Dq} (hI : Fc3 I Jm) (hl : (lam.acts.length:ℝ) ≤ 28 * Q.s^2) (θ : ℝ) :
    ((Av lam Q cP qP m Jm (nn' P m) θ I).card:ℝ) ≤ Cavoid (2^Jm) * Q.s^2 := by
  classical
  have I1 : (I.card:ℝ) ≤ ((2:ℝ)^Jm)^3 := by exact_mod_cast card_fam hI.fam
  have l1 : ((lam.acts.map fun b => b.t).toFinset.card:ℝ) ≤ (lam.acts.length:ℝ) := by
    have := List.toFinset_card_le (lam.acts.map fun b => b.t); rw [List.length_map] at this; exact_mod_cast this
  have s1 := H.s0
  have s0 : 0 < Q.s := by linarith
  have n1 : ((2:ℝ)^(Jm + nn' P m)) + 1 ≤ (2*2^Jm+1)*Q.s^2 := by
    have ss : Q.s ≤ Q.s^2 := by nlinarith
    nlinarith [H.depth, mul_le_mul_of_nonneg_left ss (by positivity : (0:ℝ) ≤ 2 * 2^Jm)]
  unfold Av
  refine le_trans (Nat.cast_le.mpr (Finset.card_union_le _ _)) ?_
  rw [Nat.cast_add]
  suffices h1 : (((I.biUnion fun q => (Finset.range (2 ^ ((Jm - q.1) + nn' P m) + 1)).image fun j =>
      tplane (Vq Q cP qP m Jm (nn' P m) θ q) ((Jm - q.1) + nn' P m) j).card) : ℝ) ≤
      ((2:ℝ)^Jm)^3 * ((2*2^Jm+1)*Q.s^2) by
    unfold Cavoid; linarith
  refine le_trans (Nat.cast_le.mpr Finset.card_biUnion_le) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _q ∈ I, (2*2^Jm+1)*Q.s^2 := by
      refine Finset.sum_le_sum fun q _ => ?_
      refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
      rw [Finset.card_range]; push_cast
      exact (add_le_add_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show Jm - q.1 + nn' P m ≤ Jm + nn' P m by omega)) 1).trans n1
    _ = (I.card:ℝ) * ((2*2^Jm+1)*Q.s^2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

theorem Gn.crossings {ω Hb Cm : ℝ} {pure exc : Finset Dq} {vel : Dq → V3_D}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}
    (f : Fl Pal P Q lam k cP a ω Hb Cm qP m Jm θ pure exc vel F Fp) :
    (Fintype.card (DD Q cP qP m Jm (nn' P m) θ (pure ∪ exc) F Fp).K:ℝ) ≤ Ctime (2^Jm) * Q.s^2 := by
  refine f.num.2.trans ?_
  change 2 * ((2 ^ Jm : ℕ):ℝ) * (((2^Jm * 2^nn' P m : ℕ):ℝ)^2) * (5 : ℕ) ≤ _
  rw [← pow_add]; push_cast
  calc _ ≤ 2 * (2:ℝ)^Jm * (2 * 2^Jm * Q.s)^2 * 5 := by gcongr; exact H.depth
    _ = _ := by unfold Ctime; ring
end FH.QF
#print axioms FH.QF.Gn.Avc
#print axioms FH.QF.Gn.bad_volume
#print axioms FH.QF.Gn.crossings
