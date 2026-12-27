/-
One choice of the crossing times with a simultaneous kernel comparison. No positivity assumption on either the child or parent kernels.
-/
import FH.L8_Price
import FH.L8_Choice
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

set_option maxHeartbeats 1500000 in
theorem choose_step {S : State} {P₀ : Params} {ext : Ext} {m : ℕ}
    (hS : MOk P₀ c S) (hN : Near c Q) (hs : 2 * (S.P.B : ℝ) ≤ Q.s) (h : Big Q)
    (hr : Rok Q lam) (he : ext.ok Q lam) (w : Wid Q D.J) (eq : Fin m ≃ D.K) (wm : Word)
    (num : ∀ κ, slot D κ < Pal.N) (fit : Pal.lo Pal.N ≤ Q.len / 2 ^ (D.J + 1))
    (hm : (m : ℝ) ≤ 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2) :
    ∃ (eq' : Fin m ≃ D.K) (s : D.K → ℝ), Tim D Pal Q s ∧
      ∀ x : V8 → ℝ, (∀ v, lower (x v) (Zfree S 0 .open_ (QG.ch Q v) (rc Q lam wm (lK Q s eq') v))) →
      lower (∑ v, x v - (cost P₀ Pal + 1) * Q.s ^ 2) (Zfree S 0 ext Q lam) := by
  classical
  let H := (Fin m → ℝ) × Equiv.Perm (Fin m)
  let good : H → Prop := fun p => StrictMono p.1 ∧ p.1 ∘ p.2.symm ∈ slots D Pal Q eq
  let e1 := fun i => evK D Q (eq i)
  let Y : H → V8 → ℝ≥0∞ := fun p v =>
    Zfree S 0 .open_ (QG.ch Q v) (rc Q lam wm (lst p.1 (e1 ∘ p.2)) v)
  have valid : ∃ p, good p := by
    obtain ⟨t,σ,ht⟩ := nonempty_sorted Pal Q eq
    exact ⟨(t,σ),ht⟩
  have hu : ∀ b ∈ lam.acts, b.u.x ∈ Q.sites ∧ Q.t0 < b.t ∧ b.t < Q.t1 ∧ b.t ≠ QG.pt Q 1 :=
    fun b hb => ⟨(hr.wf b hb).1, (hr.wf b hb).2.1, (hr.wf b hb).2.2.1, hr.tm b hb⟩
  have ok : ∀ i, (e1 i).ok Q.sites :=
    fun i => ok_ev h w (eq i).1.2.1.2 (List.get_mem _ (eq i).2)
  have τ0 := S.P.hτ
  have amp : ∀ i t, S.P.τ / 2 ≤ ampL S.P 0 z3 (t,e1 i) := fun i t => (ampz _ _ rfl).ge
  have meas : MeasurableSet (slots D Pal Q eq) := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have pos : (∀ p, good p → ∃ x : V8 → ℝ, ∀ i, lower (x i) (Y p i)) → 0 < Zfree S 0 ext Q lam := by
    intro all
    obtain ⟨F,mF,bF,pF⟩ := assemble (two h) hS.pot hS.meas hS.supp (wm := wm) hu he e1 ok
      (slots_cr h w eq num fit) (by positivity : 0 ≤ S.P.τ / 2) amp
    have hv : 0 < volume (slots D Pal Q eq) := by
      rw [slots_vol]; exact ENNReal.ofReal_pos.mpr (pow_pos Pal.hlen m)
    refine lt_of_lt_of_le (positive meas hv e1 (fun t ht i =>
      ⟨(slots_cr h w eq num fit t ht i).1,(slots_cr h w eq num fit t ht i).2.1⟩) mF ?_) bF
    intro t σ st hσ
    obtain ⟨x,hx⟩ := all (t,σ) ⟨st,hσ⟩
    refine lt_of_lt_of_le ?_ (pF t σ st hσ x (fun i _ => hx i))
    positivity
  have s0 : 0 < Q.s := by linarith [B8 hS.d1]
  have gl : ∀ X : ℝ, (∀ p, good p → ∃ x : V8 → ℝ, X ≤ ∑ i, x i ∧ ∀ i, lower (x i) (Y p i)) →
      lower (X - cost P₀ Pal * Q.s ^ 2) (Zfree S 0 ext Q lam) := by
    intro X hx
    refine cutoff hS hN hs h hm ?_
    rw [← slots_vol (Q := Q) eq]
    refine collect (two h) hS.pot hS.meas hS.supp (wm := wm) hu he e1 ok meas
      (slots_cr h w eq num fit) (by positivity) amp (slots_inj h w eq num fit) X ?_
    intro t σ st hσ
    obtain ⟨x,hx,lo⟩ := hx (t,σ) ⟨st,hσ⟩
    exact ⟨x,hx,fun i _ => lo i⟩
  obtain ⟨⟨t,σ⟩,⟨st,hσ⟩,hp⟩ := sample valid pos (show 0 < Q.s ^ 2 by positivity) gl
  let g := σ.trans eq
  refine ⟨g,fun κ => t (g.symm κ),tim_of g num fit (slots_perm eq σ t hσ),fun x hx => ?_⟩
  rw [lst_eq] at hx
  rw [add_mul, one_mul]
  exact hp x hx

end FH.L8
#print axioms FH.L8.choose_step
