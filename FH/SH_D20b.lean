/-
FH.SH_D20b: **Lemma D.20** as `DR.D_20g`, from Theorem D.14 (`DR.D_14g`, the assertion (P5)) and the repaired Lemma D.8′ (`D8atO`). `D_18v` is proved in FH.HX_WP, the placement of the pins in FH.K_Pl, the coarse grid in FH.SH_Iter.
No axioms, no `sorry`.
-/
import FH.SH_D20
import FH.X_D20
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette} {Ok : State → ℝ → Prop}
set_option maxHeartbeats 4000000 in
/-- the coarse grid for one adjusted record, all constants explicit -/
theorem cell20 {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) {O : Params → Box → Record → Prop} {cH C₁ Cρ K' L₀ L : ℝ} (hL : 0 ≤ L) (hK' : 0 ≤ K')
    (hraw : ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → P5At c Pal L S W.s → Near c W →
      2 * (P₀.B : ℝ) ≤ W.s → ext.ok W lamW → I.Nonempty → (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      O S.P Q lam → RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I → CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-c.Csep) ≤ |a.t - t|) →
      FH.X.SlotsC Pal S.P c.Csep (2 * (P₀.B : ℝ)) ζ₀ Q lam W lamW I → (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ min cH (c.hstar / (2 * max c.Cra 1)) →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - L * (|C₁| + |Cρ|) * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I + W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW))
    {H : ℝ≥0∞} {Q : Box} {lam : Record} {e : ℕ} {k : Tile → ℤ} {N : ℕ} {u : Fin N → Unit1} {f : Fin N → Face} {s t : Fin N → ℝ} {ext : Ext}
    (h : Pn S.P c H Q lam e k c.Csep u f s t) (hO : O S.P Q (addPins lam u f t)) (hext : ext.ok Q lam) (h5 : P5At c Pal L S Q.s) (he : 1 ≤ e) (hL0 : L₀ ≤ Q.s) (hb1 : 2 * (P₀.B : ℝ) < Q.s / 2 ^ e) (hb3 : 3 * Q.s ^ S.P.ζ ≤ Q.s / 2 ^ e) (h9 : 2 ≤ Q.s ^ S.P.σ)
    {An : ℝ} (hAe : An = (1 + 24 * Ys (2 * 4 ^ e) e) / (Q.s / 2 ^ e) ^ 2) (hA1 : An ≤ 1 / 64) (hA2 : An ≤ min cH (c.hstar / (2 * max c.Cra 1))) (hA3 : An ≤ c.hstar)
    (hgap : Q.s ^ (-c.Csep) ≤ Pal.gap) (hcap : 4 * Q.s ^ (-c.Csep) * (4 * Q.s ^ (2 + 3 * S.P.σ) + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2) + 1) ≤ Pal.len) :
    lower (S.P.p * Q.vol - 8 ^ e * (eA L (|C₁| + |Cρ|) K' (2 * (P₀.B : ℝ)) An S.P.σ S.P.ζ (TT S.P H Q.s) Q.s +
        (288 * Q.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log (Q.s ^ (-c.Csep))|))) -
      L * (|C₁| + |Cρ|) * (10 * ((2 : ℝ) ^ (-S.P.σ)) ^ e * TT S.P H Q.s + 192 * Q.s ^ 2)) (Zfree S 0 ext Q (addPins lam u f t)) := by
  classical
  have hD := h.Dpos
  have hY : (0:ℝ) ≤ 2 * 4 ^ e := by positivity
  have hAn0 : 0 ≤ An := by have := Ys_nn hY e; rw [hAe]; positivity
  have hx : 0 < Q.s ^ (-c.Csep) := Real.rpow_pos_of_pos hD _
  have hlo := FH.Fin.lastLevel_spec S.P.B Q.s h.Bp (by have := h.Bs; have := h.b8; linarith)
  have hG : (((tms (addPins lam u f t)).card : ℕ) : ℝ) ≤ 2 * Q.s ^ (2 + 3 * S.P.σ) := by
    refine le_trans ?_ h.lenA
    have := List.toFinset_card_le ((addPins lam u f t).acts.map fun a => a.t); rw [List.length_map] at this
    exact_mod_cast this
  have g := grid (Pal := Pal) (Q₀ := Q) (l₀ := addPins lam u f t) (G := tms (addPins lam u f t)) (δ := Q.s ^ (-c.Csep)) (An := An) (e := e) hS hE (show KOk S.P c c.k₀ from hS.d1.k0) hfit hnum (Y := 2 * 4 ^ e) (M := 2 * Q.s ^ (2 + 3 * S.P.σ))
    (A0 := eA L (|C₁| + |Cρ|) K' (2 * (P₀.B : ℝ)) An S.P.σ S.P.ζ (TT S.P H Q.s) Q.s) (b := L * (|C₁| + |Cρ|)) (g := gt S.P Q (addPins lam u f t)) h.big
    (hfit.trans (by rw [show Q.len = Q.s from h.cube.2.2.2]; linarith [hlo.1, h.b8])) hY hAe.ge hA1 hx hgap (le_trans (by gcongr; linarith) hcap) (by positivity) (gt_nn hD _)
    (fun W r I v em n => leaf hS hL hK' hraw h hO h5 he hL0 hb1 hb3 h9 le_rfl hAn0 hA2 hA3 n) e 0 (by omega) (by omega) Q (addPins lam u f t) Finset.univ (fun _ => 0) id ext
    (Nd.mono (nd_root h) (by simp)) (by cases ext <;> [trivial; exact ⟨⟨hext.1.out, hext.1.lo⟩, hext.2⟩])
  refine le_trans ?_ g
  rw [EReal.coe_le_coe_iff]
  have r1 := mul_le_mul_of_nonneg_left (rs_root h) (show 0 ≤ L * (|C₁| + |Cρ|) by positivity)
  have r2 : 0 ≤ 288 * Q.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log (Q.s ^ (-c.Csep))|) := by positivity
  linarith
end FH.QG.SH
