/-
Regular subdivision of a near-cube into eight. The sharp correction is charged to the child area, and the weight loss is bounded by a constant times the parent area.
-/
import FH.L8_Data
import FH.L8_Select
import FH.L8_Regular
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

variable {P₀ : Params} {S : State} {ext : Ext} {A : ℝ}

theorem split (hS : MOk P₀ c S) (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N)
    (hN : Near c Q) (he : ext.ok Q lam) (reg : Regular Pal S.P Q lam a)
    (ha : ∀ g, |a g| ≤ A + 300 / Q.s ^ 2) (hA : A ≤ 1 / 128) (hs : 2 * (S.P.B : ℝ) ≤ Q.s) :
    ∃ (r : V8 → Record) (u : V8 → Face → ℝ),
      ∑ v, (QG.ch Q v).vol = Q.vol ∧
      (∀ v, Near c (QG.ch Q v) ∧ Regular Pal S.P (QG.ch Q v) (r v) (u v) ∧
        ∀ g, |u v g| ≤ A + 300 / (QG.ch Q v).s ^ 2) ∧
      ∀ x : V8 → ℝ, (∀ v, lower (x v) (Zfree S 0 .open_ (QG.ch Q v) (r v))) →
        lower (∑ v, x v - (cost P₀ Pal + 1) * Q.s ^ 2) (Zfree S 0 ext Q lam) := by
  classical
  have hd := hS.d1
  have h8 := B8 hd
  have hB : 0 < S.P.B := by
    have : (0:ℝ) < S.P.B := by linarith
    exact_mod_cast this
  have fit : Pal.Fits S.P.B := by rw [hS.same.B]; exact hfit
  have num : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N := by rw [hS.same.B]; exact hnum
  have hp : 0 < Q.s := by linarith
  have h := big_of hd (by linarith) (by linarith) hN
  have hr := wall hd hN hs fit reg
  let j := lastLevel S.P.B (Q.s / 2)
  have w := wr_of (J := j) hd hs hN rfl
  obtain ⟨f,N,M,u,Y,data,hu⟩ := bounded_data h hr hB hs reg ha j
  have h1 : ∀ e, |u e| ≤ A + 300 / (Q.s / 2) ^ 2 := fun e => (hu e).trans (anchor_step hp)
  have us : Usm S.P u := fun e => (h1 e).trans ((small_step hA (by linarith)).trans
    (le_add_of_nonneg_right (by positivity)))
  obtain ⟨b,hb⟩ := par8 (demp Q lam) (demp_zero h hr reg.par)
  have nm := slot_of w data us b num
  have pf : Pal.lo Pal.N ≤ Q.len / 2 ^ (j+1) := le_trans fit (by linarith [w.len,w.lo])
  obtain ⟨eq,s,ht,hx⟩ := choose_step hS hN hs h hr he w.wid
    (Fintype.equivFin (mkD j N b).K).symm (mW' Pal Q j M b) nm pf (cardK w data us b)
  have st : St Pal S.P Q lam j f N M u Y b s (lK Q s eq) :=
    ⟨h,hr,w.wid,hB,hs,rfl,data,hb,ht,lK_isL eq,cnt_of hd w h data us⟩
  refine ⟨rq Pal Q lam j M b (lK Q s eq), anchors a u, vol_sum h,
    fun v => ⟨near_ch hd hd.k0 h hN v, child_regular eq st reg v, fun g => ?_⟩,hx⟩
  rw [ch_s]
  refine anchors_abs (fun g => (ha g).trans ?_) h1 v g
  exact (le_add_of_nonneg_right (by positivity)).trans (anchor_step hp)

end FH.L8
#print axioms FH.L8.split
