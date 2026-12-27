/-
Exclude those phases where an inherited action would hit a subcell time plane. For a displaced outside cell the speed can be as small as 2^{-N}.
-/
import FH.C8_Align
import FH.QF_Tm
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {lam : Record} {θ δ : ℝ} {N : ℕ}

def intercept (Q : Box) (k i : ℕ) :=
  if i = 0 then Q.t0 else if i < 2^k then (base Q:ℝ) + Q.s * i / 2^k else Q.t1
theorem affine (h : Fit c Q V k) (ht : V.t0 = θ + base Q) (hi : i ≤ 2^k) :
    Z Q V k i = intercept Q k i + tB k i * θ := by
  have l : V.len = Q.s := (sub_eq_zero.mp (abs_nonpos_iff.mp h.cube.2.2.2)).trans h.same.symm
  unfold Z warp intercept tB tplane
  rw [l,ht]
  split_ifs <;> first | omega | ring
def zeroP (Q : Box) (Jm N : ℕ) (z : ℕ × ℕ × ℕ) : ℝ := intercept Q Jm z.1 + (intercept Q Jm z.2.1 - intercept Q Jm z.1) * z.2.2 / 2 ^ N
def excluded (Q : Box) (lam : Record) (Jm N : ℕ) (δ : ℝ) : Set ℝ := {θ | ∃ z, Vd Jm N z ∧ ∃ b ∈ lam.acts, |zeroP Q Jm N z + zB Jm N z * θ - b.t| < δ}
theorem excluded_m (Q : Box) (lam : Record) (Jm N : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) : volume (excluded Q lam Jm N δ) ≤ ENNReal.ofReal (((2 ^ Jm + 1) ^ 2 * (2 ^ N + 1) : ℝ) * lam.acts.length * (2 * δ * 2 ^ N)) := by
  classical
  let Z : Finset (ℕ × ℕ × ℕ) := (Finset.range (2 ^ Jm + 1) ×ˢ Finset.range (2 ^ Jm + 1) ×ˢ Finset.range (2 ^ N + 1)).filter (Vd Jm N)
  let e := Z.equivFin.symm
  have mz : ∀ z, Vd Jm N z → z ∈ Z := fun z hz => Finset.mem_filter.2 ⟨by
    obtain ⟨h1, h2, -, h4, -⟩ := hz; simp only [Finset.mem_product, Finset.mem_range]; omega, hz⟩
  have M := D_13_5_measure Z.card lam.acts.length (fun i => zeroP Q Jm N (e i).1) (fun i => zB Jm N (e i).1) (fun j => (lam.acts.get j).t) 1 (2 ^ N) δ one_pos (by positivity) hδ fun i => by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := (Finset.mem_filter.1 (e i).2).2
    exact spd h1 h2 h3 h4 h5 h6
  refine (measure_mono fun θ hθ => ?_).trans (M.trans (ENNReal.ofReal_le_ofReal ?_))
  · obtain ⟨z, hz, b, hb, h⟩ := hθ
    obtain ⟨j, hj⟩ := List.get_of_mem hb
    refine ⟨e.symm ⟨z, mz z hz⟩, j, ?_⟩
    simp only [Equiv.apply_symm_apply]; rw [hj]; exact h
  · rw [div_one]
    have : (Z.card : ℝ) ≤ (2 ^ Jm + 1) ^ 2 * (2 ^ N + 1) := by
      have : Z.card ≤ (2 ^ Jm + 1) * ((2 ^ Jm + 1) * (2 ^ N + 1)) := (Finset.card_filter_le _ _).trans (by simp only [Finset.card_product, Finset.card_range]; exact le_rfl)
      calc (Z.card : ℝ) ≤ (((2 ^ Jm + 1) * ((2 ^ Jm + 1) * (2 ^ N + 1)) : ℕ) : ℝ) := Nat.cast_le.2 this
        _ = _ := by push_cast; ring
    gcongr

variable (h : Fit c Q V k) (ht : V.t0 = θ + base Q)
  (hb : θ ∉ excluded Q lam k N δ)
include h ht hb

theorem clear (he : ∀ b ∈ lam.acts, δ ≤ |b.t - Q.t0| ∧ δ ≤ |b.t - Q.t1|)
    (hu : ∀ i, u i < 2 ^ k) (hi : i ≤ 2 ^ N) (b : Action) (hm : b ∈ lam.acts) :
    δ ≤ |b.t - tplane (cell Q V k u) N i| := by
  have a := (h.ends hu).2.2.1
  have z : (cell Q V k u).t0 = Z Q V k (u 2) := by simp [cell,grid,Gd.bx]
  rw [tplane,z,a]
  have hn := h.num
  have h2 := hu 2
  by_cases hl : u 2 = 0 ∧ i = 0
  · simpa only [hl.1, hl.2, Z, warp_lo, Nat.cast_zero,mul_zero,zero_div,add_zero] using (he b hm).1
  by_cases hr : u 2 + 1 = 2^k ∧ i = 2^N
  · rw [hr.1,hr.2]
    simp only [Z,warp_hi _ _ (by positivity : 0 < 2^k),Nat.cast_pow,Nat.cast_ofNat,
      mul_div_cancel_right₀ _ (by positivity : (2:ℝ)^N ≠ 0),add_sub_cancel]
    exact (he b hm).2
  by_contra! hh
  refine hb ⟨(u 2,u 2+1,i),⟨Nat.lt_succ_self _,h2,by simp;omega,hi,hl,hr⟩,b,hm,?_⟩
  rw [abs_sub_comm] at hh
  rw [affine h ht h2.le,affine h ht h2] at hh
  convert hh using 3
  simp only [zeroP,zB]
  ring

theorem avoids (hd : 0 < δ) (b : Action) (hm : b ∈ lam.acts) :
    b.t ∉ Sm3 (grid Q V k) := by
  rintro ⟨i,⟨i0,hi⟩,eq⟩
  change i < 2^k at hi
  have e : Z Q V k i = b.t := by simpa [grid] using eq
  refine hb ⟨(i,i+1,0),⟨Nat.lt_succ_self _,hi,fun h => i0.ne' h.1, Nat.zero_le _,fun h => i0.ne' h.1,
    fun t => (ne_of_gt (by positivity : (0:ℕ)<2^N)) t.2.symm⟩,b,hm,?_⟩
  rw [affine h ht hi.le] at e
  simpa only [zeroP,zB,Nat.cast_zero,mul_zero,zero_div,add_zero,e,sub_self,abs_zero] using hd
end FH.C8
#print axioms FH.C8.clear
