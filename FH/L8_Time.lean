/-
Every new crossing can use its full slot, including identical labels on distinct pieces.
-/
import FH.L8_Wall
import FH.L8_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

theorem same_time {s' : D.K → ℝ} (h : Big Q) (w : Wid Q D.J)
    (ht : Tim D Pal Q s) (ht' : Tim D Pal Q s') {κ κ' : D.K}
    (he : evK D Q κ = evK D Q κ') (hx : s κ = s' κ') : κ = κ' := by
  classical
  by_contra hne
  let t := Function.update s κ' (s' κ')
  have h1 : t κ = s κ := Function.update_of_ne hne _ _
  have h2 : t κ' = s' κ' := Function.update_self _ _ _
  have hg : t κ = t κ' := h1.trans (hx.trans h2.symm)
  have hh : Tim D Pal Q t := by
    refine ⟨ht.num, ht.fit, fun k => ?_, fun k => ?_⟩
    · by_cases hk : k = κ'
      · subst k; rw [h2]; exact ht'.s1 _
      · simp only [t, Function.update_of_ne hk]; exact ht.s1 _
    · by_cases hk : k = κ'
      · subst k; rw [h2]; exact ht'.s2 _
      · simp only [t, Function.update_of_ne hk]; exact ht.s2 _
  have hs : site Q D.J (lo2 D κ.1) 0 = site Q D.J (lo2 D κ'.1) 0 := (FreeEvent.move.inj he).1
  have hc : κ'.1.1.2.2 = κ.1.1.2.2 := by
    have a := hh.lay κ
    have b := hh.lay κ'
    rcases f2 κ.1.1.2.2 with h1|h1 <;> rcases f2 κ'.1.1.2.2 with h2|h2 <;>
      simp only [h1,h2,Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at a b ⊢ <;>
      first | rfl | linarith
  have hv : cv κ'.1.1 0 = cv κ.1.1 0 :=
    (site_ch h w (τ := lo2 D κ.1) κ.1.2.1.2 0 _ (by rw [cv_c]; exact hc)).1 (by
      rw [hs]
      exact (site_ch h w (τ := lo2 D κ'.1) κ'.1.2.1.2 0 _ (cv_c _ _)).2 rfl)
  have bad := gap_site h w hh hne hv.symm hs
  rw [hg, sub_self, abs_zero] at bad
  exact (not_le.2 Pal.hgap) bad

variable {m : ℕ}

def slots (D : PD) (Pal : Palette) (Q : Box) (eq : Fin m ≃ D.K) : Set (Fin m → ℝ) :=
  Set.univ.pi fun i => Set.Icc (base D Q (eq i) + Pal.lo (slot D (eq i)))
      (base D Q (eq i) + Pal.lo (slot D (eq i)) + Pal.len)

theorem slots_vol (eq : Fin m ≃ D.K) : volume (slots D Pal Q eq) = er (Pal.len ^ m) := by
  unfold slots
  rw [volume_pi_pi]
  simp [Real.volume_Icc, add_sub_cancel_left, ENNReal.ofReal_pow Pal.hlen.le]

theorem tim_of (eq : Fin m ≃ D.K) (num : ∀ κ, slot D κ < Pal.N)
    (fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (D.J + 1)) {t : Fin m → ℝ} (ht : t ∈ slots D Pal Q eq) :
    Tim D Pal Q (fun κ => t (eq.symm κ)) := by
  have h := fun κ => ht (eq.symm κ) (Set.mem_univ _)
  simp only [Equiv.apply_symm_apply, Set.mem_Icc] at h
  exact ⟨num, fit, fun κ => (h κ).1, fun κ => (h κ).2⟩

theorem slots_inj (h : Big Q) (w : Wid Q D.J) (eq : Fin m ≃ D.K)
    (num : ∀ κ, slot D κ < Pal.N) (fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (D.J + 1))
    (t : Fin m → ℝ) (ht : t ∈ slots D Pal Q eq) (t' : Fin m → ℝ) (ht' : t' ∈ slots D Pal Q eq)
    (i j : Fin m) (he : evK D Q (eq i) = evK D Q (eq j)) (hx : t i = t' j) : i = j := by
  exact eq.injective (same_time h w (tim_of eq num fit ht) (tim_of eq num fit ht') he (by simpa using hx))

theorem slots_cr (h : Big Q) (w : Wid Q D.J) (eq : Fin m ≃ D.K)
    (num : ∀ κ, slot D κ < Pal.N) (fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (D.J + 1))
    (t : Fin m → ℝ) (ht : t ∈ slots D Pal Q eq) (i : Fin m) :
    Q.t0 < t i ∧ t i < Q.t1 ∧ t i ≠ QG.pt Q 1 ∧ Cr Finset.univ (QG.ch Q) (t i) (evK D Q (eq i)) := by
  have l := (tim_of eq num fit ht).lay (eq i)
  simp only [Equiv.symm_apply_apply] at l
  have T0 := pt0 Q; have T1 := pt1 Q; have T2 := pt2 Q; have hq := Q.hlen
  have T3 : Q.t1 = Q.t0 + Q.len := rfl
  refine ⟨?_, ?_, ?_, cr_ev h w (eq i).1.2.1.2 _ l⟩ <;>
    rcases f2 (eq i).1.1.2.2 with g | g <;> rw [g] at l <;>
    simp only [Fin.val_zero, Fin.val_one, zero_add, one_add_one_eq_two] at l
  · linarith
  · linarith
  · linarith
  · linarith
  · exact l.2.ne
  · exact l.1.ne'

theorem slots_perm (eq : Fin m ≃ D.K) (σ : Equiv.Perm (Fin m)) (t : Fin m → ℝ)
    (ht : t ∘ σ.symm ∈ slots D Pal Q eq) : t ∈ slots D Pal Q (σ.trans eq) := by
  intro i _
  have a := ht (σ i) (Set.mem_univ _)
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.trans_apply] using a

theorem lst_eq (eq : Fin m ≃ D.K) (t : Fin m → ℝ) :
    lK Q (fun κ => t (eq.symm κ)) eq = lst t (fun i => evK D Q (eq i)) := by
  unfold lK; congr 1; funext i; beta_reduce; rw [Equiv.symm_apply_apply]

end FH.L8
