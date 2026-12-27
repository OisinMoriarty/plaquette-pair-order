/-
Second difference for a shown history. Apply the complex estimate on
one retained representative per term, valid for all field values at once.
-/
import FH.Clip_NP_Track_Sum
import FH.E8_Diff
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Track
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k i : ℕ} {hor : Bool}

set_option maxHeartbeats 1500000 in
theorem second (r : Tower s d J hor i) {Y H : FH.C.Fld} (hy : ‖Y‖ ≤ disc s i / 2) (hh : ‖H‖ ≤ disc s i / 2)
    {T : Finset (Pl d × Fin J)} (hT : T.Nonempty) (Pr : HB d J → Prop) (vis : ∀ ω, Pr ω → Visible s.g T ω) (M : Finset (MkB d J)) :
   
    let Δ := fun Z => FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J (i + 1) hor s.g Z T Pr M - FH.R6.valB s.D s.b s.cst s.F s.q s.μ s.m d J i hor s.g Z T Pr M
    |Δ (Y+H) + Δ (Y-H) - 2 * Δ Y| ≤
      16 / disc s i^2 * ‖H‖^2 * (budget s d J hor i T).toReal := by
  classical
  dsimp only
  unfold FH.R6.valB
  by_cases w : ∃ ω : HB d J, Pr ω
  swap
  · simp only [dif_neg w,sub_self,add_zero,mul_zero,abs_zero]
    positivity
  simp only [dif_pos w]
  set ω := w.choose
  have p1 := r.pre _ le_rfl
  have hw : Visible s.g T ω := vis ω w.choose_spec
  let U := (s.S d J hor i).1
  let V := Inset.V s d J hor i
  let f := fun Z (a : V.ι) => if hul (d := d) (J := J) (V.sup a) = T then (V.val a ω M Z).re else 0
  have split (Y : FH.C.Fld) (hy : ‖Y‖ ≤ disc s i) :
      (∑' a : (U.add V).ι, if hul (d := d) (J := J) ((U.add V).sup a) = T then ((U.add V).val a ω M Y).re else 0) -
      (∑' a : U.ι, if hul (d := d) (J := J) (U.sup a) = T then (U.val a ω M Y).re else 0) = ∑' a, f Y a ∧ Summable (f Y) := by
    have e := increment r hT hw hy M
    exact ⟨e.1,e.2.1⟩
  obtain ⟨p,sp⟩ := split (Y+H) ((norm_add_le _ _).trans (by linarith))
  obtain ⟨m1,sm⟩ := split (Y-H) ((norm_sub_le _ _).trans (by linarith))
  obtain ⟨z,sz⟩ := split Y (by linarith [norm_nonneg H])
  erw [p,m1,z]
  rw [← sp.tsum_add sm, ← tsum_mul_left, ← (sp.add sm).tsum_sub (sz.mul_left 2)]
  let B := 16 / disc s i^2 * ‖H‖^2
  let N := fun a : V.ι => if hul (d:=d) (J:=J) (V.sup a) = T then cost s d J hor i a else 0
  have fin : ∑' a, er B * N a ≠ ⊤ := by
    rw [ENNReal.tsum_mul_left]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (finite p1 hT)
  have term : ∀ a, er |f (Y+H) a + f (Y-H) a - 2 * f Y a| ≤ er B * N a := by
    intro a
    dsimp only [f,N]
    by_cases ha : hul (d:=d) (J:=J) (V.sup a) = T
    · simp only [if_pos ha]
      have hp : PotOkC (agrees (s.M d J hor) (chosen s.g d J) agB) s.c s.q.R₀ (i+1)
          (pot (chosen s.g d J) (U.add V)) := p1.pot
      obtain ⟨ν,hn,ha⟩ := hw _ ha
      have loc : ∀ Z, V.val a ω M Z = V.val a ν M Z :=
        (r.view le_rfl).1 (Sum.inr a) ω ν hn ha M
      simp only [loc]
      have e := PF.sdv_le r.hc r.h1 hp (Sum.inr a) ⟨ν,hn⟩ M hy hh
      refine le_trans ?_ e
      apply ENNReal.ofReal_le_ofReal
      change |(V.val a ν M (Y+H)).re + (V.val a ν M (Y-H)).re - 2 * (V.val a ν M Y).re| ≤ ‖PF.sdv V a ν M Y H‖
      simpa [PF.sdv,Complex.mul_re] using Complex.abs_re_le_norm (PF.sdv V a ν M Y H)
    · simp [ha,er]
  have e := (FH.W.summable_of_dom term fin).2
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul, ENNReal.toReal_ofReal (show 0 ≤ B by unfold B; positivity)] at e
  exact e

end FH.RiskH.NP.Track
#print axioms FH.RiskH.NP.Track.second
