/-
I6_Read. The read of the current in (H22): for the bin l of the unit cell κ
(J ∣ m) the slope of all events plus the first derivative of the corrected
potential in the direction of the a legs of the bin is I times the increment of
the path `Q.A` over the bin. Pointwise at the retained histories.
-/
import FH.C86Q_TPath
import FH.W17_Family
import FH.V84S_Swap

open MeasureTheory Filter FH.C
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT FH.V84S
open FH.V84R (nm Sub)
open FH.Q84.Need (cutO cutV)
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

/-- a bin is a half-open interval -/
theorem bin_iff {J : ℝ} (hJ : 0 < J) {M : ℕ} (l : Fin M) (x : ℝ) : x ∈ bin J M l ↔ lft J M l < x ∧ x ≤ lft J M (l+1) := by
  have hM : 0 < M := (Nat.zero_le _).trans_lt l.isLt
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have a1 : lft J M l < x ↔ ((l:ℕ):ℝ) < x * M / J := by
    unfold lft; rw [div_lt_iff₀ hM', lt_div_iff₀ hJ]
  have a2 : x ≤ lft J M (l+1) ↔ x * M / J ≤ ((l:ℕ)+1 : ℕ) := by
    unfold lft; rw [le_div_iff₀ hM', div_le_iff₀ hJ]
  rw [a1, a2]
  have cc : ((l:ℕ):ℝ) < x * M / J ∧ x * M / J ≤ ((l:ℕ)+1 : ℕ) ↔ ⌈x * M / J⌉₊ = l + 1 := by
    rw [Nat.ceil_eq_iff (Nat.succ_ne_zero _)]; simp
  rw [cc]
  constructor
  · rintro ⟨h1, h2⟩
    have := Nat.ceil_pos.2 (div_pos (mul_pos h1.1 hM') hJ)
    unfold ix at h2; omega
  · intro h
    obtain ⟨h1, h2⟩ := cc.2 h
    refine ⟨⟨?_, ?_⟩, by unfold ix; omega⟩
    · have : 0 < x * M / J := (Nat.cast_nonneg _).trans_lt h1
      by_contra hx
      exact absurd this (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) hM'.le) hJ.le))
    · have h3 : x * M / J ≤ M := h2.trans (by exact_mod_cast l.isLt)
      rw [div_le_iff₀ hJ, mul_comm] at h3
      exact le_of_mul_le_mul_left h3 hM'

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {T : Type} [Fintype T]

/-- one a window on every bond -/
def wa (s t : ℝ) : Wins d (Link d) := ⟨fun _ => s, fun _ => t, fun _ => 0, id, fun _ => Complex.I⟩

local notation "qA" h₂ => FH.W14.coupA b ε hor d h₂

theorem sub_wa (h₂ : 2 ≤ d) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1)) (r : Readout J T) :
    Sub (noRead J) ((wa s t).O (qA h₂) h₂ k) ((wa s t).V (qA h₂) h₂ k) r (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M))
      (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J M)) Empty.elim (fun e => (l,((0 : Fin 3),e))) := by
  have hJ : (0:ℝ) < J := Jpos J
  refine ⟨fun t => t.elim, fun u x e => ?_, fun u v e => ?_⟩
  · unfold cutO Wins.O win FH.W17.ro3 phase wa
    dsimp only
    rw [bin_iff hJ, ← hs, ← ht]
    split_ifs <;> simp_all
  · unfold cutV Wins.V win FH.W17.ve3 phase wa
    dsimp only
    rw [bin_iff hJ, ← hs, ← ht]
    split_ifs <;> simp_all

/-- the first derivative of the corrections -/
theorem corr_leg (hD : D.Good) (h₂ : 2 ≤ d) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1))
    (r : Readout J T) (i : Fin 4) (e : Link d) (γ : HB d J) :
    (Interface.potN b ε P hor d J c R₀ r (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M)) (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J M)) N).on
      Finset.univ γ ∅ (update vacant i (some (.inr (l,(0,e))))) = Complex.I * (corr P J c R₀ N (qA h₂) h₂ k s t 0 e γ : ℂ) := by
  have h := (Sw.re_pot (π := Equiv.swap 0 i) (P := P) (c := c) (R₀ := R₀) (sub_wa (b := b) (ε := ε) (hor := hor) h₂ l k hs ht r) N).on Finset.univ γ ∅ (one e)
  have e1 : Sw.ren (Equiv.swap 0 i) (nm Empty.elim fun e => (l,((0 : Fin 3),e))) (one (d := d) e) =
      update (vacant : Slot (C86Z.Coord T (Pl d) (Fin M × FH.W17.Ev3 d))) i (some (.inr (l,(0,e)))) := by
    funext j
    unfold Sw.ren one
    by_cases hj : j = i
    · subst hj
      have q : Equiv.swap (0 : Fin 4) j j = 0 := Equiv.swap_apply_right _ _
      rw [q, update_self, update_self]; rfl
    · have : Equiv.swap 0 i j ≠ 0 := fun h0 => hj (by simpa using congrArg (Equiv.swap 0 i) h0)
      simp [hj, this, vacant]
  rw [e1] at h
  rw [h]
  have g := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (wins_carry (qA h₂) h₂ (wa (d := d) s t) k e)
      (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
  rw [← on_fibre] at g
  exact g

/-- the events -/
theorem slope_sum (h₂ : 2 ≤ d) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1))
    (e : Link d) (γ : HB d J) :
    ∑ i, V84Z.slope d J (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M)) γ i (l,(0,e)) =
      Complex.I * (evs (fun a => chO (qA h₂) 0 a e) k s t γ.1 : ℂ) := by
  have hJ : (0:ℝ) < J := Jpos J
  unfold evs
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hs, ht]
  unfold V84Z.slope
  generalize γ.1.1.2.2 i = q
  cases q with
  | inl a =>
    change cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M) (γ.1.2 i) (.inl a) (l,(0,e)) = _
    unfold cutO FH.W17.ro3 phase
    dsimp only
    rw [bin_iff hJ]
    split_ifs <;> simp_all
  | inr m =>
    have z : chO (qA h₂) 0 (.inr m) e = 0 := by
      have := chO_le (qA h₂) 0 (.inr m) e
      rw [show onLink e (.inr m : Ac d) = 0 from rfl, mul_zero] at this
      exact abs_nonpos_iff.1 this
    change (0:ℂ) = _
    rw [z]; simp

theorem pt_sum {M : ℕ} (l : Fin M) (e : FH.W17.Ev3 d) (G : C86Z.Coord Bool (Pl d) (Fin M × FH.W17.Ev3 d) → ℂ) :
    ∑ z, ptest l e z * G z = G (.inr (l,e)) := by
  rw [Fintype.sum_sum_type]; simp [ptest]
theorem pt_sl {M : ℕ} (l : Fin M) (e : FH.W17.Ev3 d) (g : Fin M × FH.W17.Ev3 d → ℂ) :
    V84Z.sl (T := Bool) (X := Pl d) (ptest l e) g = g (l,e) := by
  unfold V84Z.sl; simp [ptest]

theorem blk_A (hD : D.Good) (h₂ : 2 ≤ d) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1))
    (r : Readout J Bool) (p : Fin 4 → C86Z.Coord Bool (Pl d) (Fin M × FH.W17.Ev3 d) → ℂ) (i : Fin 4) (e : Link d) (hp : p i = ptest l (0,e)) (γ : HB d J) :
    V84Z.blk p ((Interface.potN b ε P hor d J c R₀ r (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M))
        (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J M)) N).on Finset.univ γ ∅) {i} =
      Complex.I * (corr P J c R₀ N (qA h₂) h₂ k s t 0 e γ : ℂ) := by
  refine (Sw.blk_one p i _).trans ?_
  rw [hp]
  exact (pt_sum l (0,e) _).trans (corr_leg hD h₂ l k hs ht r i e γ)

theorem sl_A (h₂ : 2 ≤ d) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1))
    (p : Fin 4 → C86Z.Coord Bool (Pl d) (Fin M × FH.W17.Ev3 d) → ℂ) (i : Fin 4) (e : Link d) (hp : p i = ptest l (0,e)) (γ : HB d J) :
    ∑ j, V84Z.sl (p i) (V84Z.slope d J (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M)) γ j) =
      Complex.I * (evs (fun a => chO (qA h₂) 0 a e) k s t γ.1 : ℂ) := by
  rw [hp]
  exact (Finset.sum_congr rfl fun j _ => pt_sl l (0,e) _).trans (slope_sum h₂ l k hs ht e γ)

theorem lft_st {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1)) : s ≤ t := by
  have : lft J M l ≤ lft J M (l+1) := by unfold lft; have := (Jpos J).le; gcongr; exact_mod_cast Nat.le_succ _
  linarith

section gen
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC
theorem inc_gen (k : ℕ) (e : Link d) (s t : ℝ) (h0 : 0 ≤ s) (hst : s ≤ t) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    (path b ε P hor d J c R₀ N q h₂).inc (path b ε P hor d J c R₀ N q h₂).A e k s t γ =
      evs (fun a => chO q 0 a e) k s t γ.1 + corr P J c R₀ N q h₂ k s t 0 e γ :=
  wch_inc q h₂ hD h hm hloc h9 hν hδ hC k 0 e s t h0 hst γ hγ
end gen

/-- **The read of the current** -/
theorem read_A (h₂ : 2 ≤ d) {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (hloc : LocT b ε hor d (FH.W14.coupA b ε hor d h₂) h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂ Cs δ₀)
    (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs) {M : ℕ} (l : Fin M) (k : ℕ) {s t : ℝ} (h0 : 0 ≤ s) (hs : (k:ℝ) + s = lft J M l) (ht : (k:ℝ) + t = lft J M (l+1))
    (r : Readout J Bool) (p : Fin 4 → C86Z.Coord Bool (Pl d) (Fin M × FH.W17.Ev3 d) → ℂ) (i : Fin 4) (e : Link d) (hp : p i = ptest l (0,e))
    (γ : HB d J) (hγ : γ ∈ Ts d J) :
    ∑ j, V84Z.sl (p i) (V84Z.slope d J (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M)) γ j) +
      V84Z.blk p ((Interface.potN b ε P hor d J c R₀ r (cutO d (FH.W17.ro3 b ε hor d h₂) (bin J M))
        (cutV b ε hor d (FH.W17.ve3 b ε hor d h₂) (bin J M)) N).on Finset.univ γ ∅) {i} =
      Complex.I * (((path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).inc (path b ε P hor d J c R₀ N (FH.W14.coupA b ε hor d h₂) h₂).A e k s t γ : ℝ) : ℂ) :=
  (congrArg₂ (· + ·) (sl_A h₂ l k hs ht p i e hp γ) (blk_A hD h₂ l k hs ht r p i e hp γ)).trans
    (((mul_add _ _ _).symm.trans (congrArg (fun x : ℂ => Complex.I * x) (Complex.ofReal_add _ _).symm)).trans
      (congrArg (fun x : ℝ => Complex.I * (x : ℂ)) (inc_gen (FH.W14.coupA b ε hor d h₂) h₂ hD h hm hloc h9 hν hδ hC k e s t h0 (lft_st l k hs ht) γ hγ).symm))
end FH.I6
#print axioms FH.I6.read_A
