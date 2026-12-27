/-
FH.SH_D17b: Theorem D.17 at one side `D` with all constants explicit (`cell17`): the grid for a cube field, the cells of `K` paid by Lemma D.17″, the others by (P5) or Lemma D.8′. No axioms, no `sorry`.
-/
import FH.SH_D17a
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {A : PriorPreds} {P₀ : Params} {c : DConst} {Pal : Palette}
open Classical in
/-- cost of the cell `κ` -/
def Fc17 (L C3 K' a η η' s Er Z : ℝ) (K : Finset K3) (pE b : K3 → ℝ) (κ : K3) : ℝ :=
  if κ ∈ K then a ^ 2 * ((1 + η') * s ^ 3) * pE κ else 2 * L * (1 + C3) * ((a * (b κ + η)) ^ 2 * s ^ 3) + L * (1 + C3) * Er + K' * Z
set_option maxHeartbeats 4000000 in
theorem cell17 {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) {O : Params → Box → Record → Prop} {cH C₁ Cρ K' L₀ L Cs : ℝ} (hL : 0 ≤ L) (hK' : 0 ≤ K')
    (hraw : ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
      0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → P5At c Pal L S W.s → Near c W →
      2 * (P₀.B : ℝ) ≤ W.s → ext.ok W lamW → I.Nonempty → (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
      O S.P Q lam → RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I → CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Cs) ≤ |a.t - t|) →
      FH.X.SlotsC Pal S.P Cs (2 * (P₀.B : ℝ)) ζ₀ Q lam W lamW I → (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
      RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → 0 ≤ Ha → Ha ≤ min cH (c.hstar / (2 * max c.Cra 1)) →
      (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
      lower (S.P.p * W.vol - L * (|C₁| + |Cρ|) * (T0 ^ 2 * W.s ^ 3 + N0 ^ 2 * W.s ^ 3 + W.s ^ 2 + rawSum S.P h W lamW I + W.s ^ (2 + 20 * S.P.σ)) -
        K' * (Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + badVol S.P h W lamW I) + EL) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + Q.s ^ 2 * (1 + Real.log Q.s)))
        (Zfree S 0 ext W lamW))
    {Q : Box} {lam : Record} {ext : Ext} {A₅ : ℝ} (hA : ClassA S.P A₅ Cs Q lam) (hcp : CapsNear Q lam) (hO : O S.P Q lam) (hQ : Near c Q) (hext : ext.ok Q lam) (h5 : P5At c Pal L S Q.s) (hD1 : 1 ≤ Q.s)
    {e : ℕ} (he : 1 ≤ e) (hL0 : L₀ ≤ Q.s) (hb1 : 2 * (P₀.B : ℝ) < Q.s / 2 ^ e) (hb3 : 3 * Q.s ^ S.P.ζ ≤ Q.s / 2 ^ e) {l : FluxSys_D} {g : K3 → Face → ℝ} {b : K3 → ℝ} (hg : CubeField l e g b)
    {a Y An η η' Z : ℝ} (ha : 0 ≤ a) (hη : 0 ≤ η) (hY : 0 ≤ Y) (hAe : (1 + 24 * Ys Y e) / (Q.s / 2 ^ e) ^ 2 ≤ An) (hAη : An ≤ a * η) (hA1 : An ≤ 1 / 128) (hag : ∀ k f, |a * gx e g k f| ≤ 1 / 128)
    (hHa : ∀ κ ∈ cubes e, a * (b κ + η) ≤ min (min cH (c.hstar / (2 * max c.Cra 1))) c.hstar)
    (hfl : ∀ T ∈ allTiles S.P.B Q, T.j ≤ e → |flux S.P Q lam T - a * me (gx e g) e (0, 0, 0) T.f T.j (T.k1, T.k2) * T.width Q ^ 2| ≤ Y)
    (hterm : ∀ bv : ℝ, 0 ≤ bv → bv ≤ 2 * Q.s ^ (-10 * S.P.σ) * TT S.P ⊤ Q.s → Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 + bv) + 2 * Q.s ^ (-10 * S.P.σ) * TT S.P ⊤ Q.s) + (max (2 * (P₀.B : ℝ)) (2 * Q.s ^ S.P.ζ)) * Q.s ^ S.P.σ * TT S.P ⊤ Q.s / Q.s + Q.s ^ 2 * (1 + Real.log Q.s) ≤ Z)
    {K : Finset K3} (hK : ∀ k ∈ K, (0 < k.1 ∧ k.1 + 1 < 2 ^ e) ∧ (0 < k.2.1 ∧ k.2.1 + 1 < 2 ^ e) ∧ 0 < k.2.2 ∧ k.2.2 + 1 < 2 ^ e) {pE : K3 → ℝ} (hpE : ∀ k, 0 ≤ pE k)
    (hexp : ∀ κ ∈ K, ∀ (W : Box) (r : Record) (u : Face → ℝ), W.IsNearCube (c.k₀ / 2 + 4 * c.cP) → W.s = Q.s / 2 ^ e → Regular Pal S.P W r u → (∀ f, |u f - a * g κ f| ≤ An) →
      lower (S.P.p * W.vol - a ^ 2 * W.vol * pE κ) (Zfree S 0 .open_ W r))
    (hv1 : c.k₀ / 2 + 4 * c.cP ≤ Q.s / 2 ^ e) (hv2 : 7 * (c.k₀ / 2 + 4 * c.cP) ≤ η' * (Q.s / 2 ^ e))
    (hgap : Q.s ^ (-Cs) ≤ Pal.gap) (hcap : 4 * Q.s ^ (-Cs) * (4 * Q.s ^ (2 + 3 * S.P.σ) + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2) + 1) ≤ Pal.len) :
    lower (S.P.p * Q.vol - (∑ κ ∈ cubes e, Fc17 L (|C₁| + |Cρ|) K' a η η' (Q.s / 2 ^ e) (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) Z K pE b κ +
        8 ^ e * (288 * Q.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log (Q.s ^ (-Cs))|))) -
      L * (|C₁| + |Cρ|) * (A₅ * (2 : ℝ) ^ (-(S.P.σ * e)) * TT S.P ⊤ Q.s)) (Zfree S 0 ext Q lam) := by
  classical
  have hD : 0 < Q.s := by linarith
  have hd := hS.d1
  have hb8 := B8 hd
  have eB : S.P.B = P₀.B := hS.same.B
  have p2 : (1 : ℝ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have hBQ : 2 * (S.P.B : ℝ) ≤ Q.s := by rw [eB]; exact hb1.le.trans (div_le_self hD.le p2)
  have hBp : 0 < S.P.B := by have : (0:ℝ) < S.P.B := by linarith
                             exact_mod_cast this
  have hd0 : 0 < Q.s / 2 ^ e := by positivity
  have hAn0 : 0 ≤ An := le_trans (by have := Ys_nn hY e; positivity) hAe
  have hx : 0 < Q.s ^ (-Cs) := Real.rpow_pos_of_pos hD _
  have hlo := FH.Fin.lastLevel_spec S.P.B Q.s hBp (by linarith)
  have hcP : (0 : ℝ) ≤ c.cP := le_trans (by positivity) hd.cPb
  have hk0 : 0 ≤ c.k₀ := by have := hd.k0; have : (0:ℝ) ≤ b₀ := by positivity
                            linarith
  have hG : (((tms lam).card : ℕ) : ℝ) ≤ 2 * Q.s ^ (2 + 3 * S.P.σ) := by
    refine le_trans ?_ (lenV hA hQ)
    have := List.toFinset_card_le (lam.acts.map fun a => a.t); rw [List.length_map] at this
    exact_mod_cast this
  have hgb : ∀ k, In e k → ∑ f, gx e g k f = 0 := fun k hk => by
    have := hg.bal k (mem_cubes.2 hk)
    rw [← this]; exact Finset.sum_congr rfl fun f _ => by unfold gx; rw [if_pos (mem_cubes.2 hk)]
  have hlen : Pal.lo Pal.N ≤ Q.len / 2 ^ lastLevel S.P.B Q.s := by
    refine le_trans hfit ?_
    have h1 := kn_le hd (by linarith : (8192:ℝ) ≤ Q.s) (by linarith : (S.P.B : ℝ) ≤ Q.s)
    have h2 := (abs_le.1 hQ.2.2.2).1
    have h3 : 0 < (2:ℝ) ^ lastLevel S.P.B Q.s := by positivity
    have h4 : Q.s / 2 ^ lastLevel S.P.B Q.s * (7 / 8) ≤ Q.len / 2 ^ lastLevel S.P.B Q.s := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) h3.le
    linarith [hlo.1]
  have hLC : 0 ≤ L * (|C₁| + |Cρ|) := by positivity
  have hleaf : ∀ κ W r I u em, NdV Pal S.P c Q lam (tms lam) (Q.s ^ (-Cs)) a (gx e g) (Ys Y e) An (2 * Q.s ^ (2 + 3 * S.P.σ) + e * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2)) e e κ W r I u em →
      lower (S.P.p * W.vol - Fc17 L (|C₁| + |Cρ|) K' a η η' (Q.s / 2 ^ e) (Q.s ^ 2 + Q.s ^ (2 + 20 * S.P.σ)) Z K pE b κ - L * (|C₁| + |Cρ|) * RS S.P.B e e (gt S.P Q lam) W I em) (Zfree S 0 .open_ W r) := by
    intro κ W r I u em n
    have hκ : κ ∈ cubes e := mem_cubes.2 n.idx
    have gκ : ∀ f, gx e g κ f = g κ f := fun f => by unfold gx; rw [if_pos hκ]
    unfold Fc17
    by_cases hk : κ ∈ K
    · rw [if_pos hk]
      obtain ⟨k1, k2, k3⟩ := hK κ hk
      obtain ⟨q1, q2⟩ := n.inner k1 k2 k3
      have hnc := n.nc he
      refine le_trans ?_ (hexp κ hk W r _ hnc n.s q1 fun f => by rw [gκ, add_sub_cancel_left]; exact q2 f)
      rw [EReal.coe_le_coe_iff]
      have v1 := vol_nc (η := η') hnc (by positivity) (by rw [n.s]; exact hd0) (by rw [n.s]; exact hv1) (by rw [n.s]; exact hv2)
      rw [n.s] at v1
      have v2 : a ^ 2 * W.vol * pE κ ≤ a ^ 2 * ((1 + η') * (Q.s / 2 ^ e) ^ 3) * pE κ := by have := hpE κ; gcongr
      have v3 : 0 ≤ RS S.P.B e e (gt S.P Q lam) W I em := Finset.sum_nonneg fun T _ => gt_nn hD _ _
      have := mul_nonneg hLC v3
      linarith
    · rw [if_neg hk]
      have hb := hHa κ hκ
      simp only [le_min_iff] at hb
      have hbn : 0 ≤ b κ := (abs_nonneg _).trans (hg.bnd κ hκ .tlo)
      have h := leafV (δ := Q.s ^ (-Cs)) (Ha := a * (b κ + η)) (Z := Z) (Cs' := 0) hS hL hK' hraw hA hO h5 hD1 he hL0 hb1 hb3 le_rfl (by positivity) (le_min hb.1.1 hb.1.2) hb.2 hterm n (fun f => by
        rw [gκ, abs_mul, abs_of_nonneg ha]
        have := mul_le_mul_of_nonneg_left (hg.bnd κ hκ f) ha
        linarith)
      refine le_trans (le_of_eq ?_) h
      congr 1
  have G := gridV (Pal := Pal) (Q₀ := Q) (l₀ := lam) (G := tms lam) (δ := Q.s ^ (-Cs)) (a := a) (gg := gx e g) (An := An) (e := e) hS hE (show KOk S.P c c.k₀ from hS.d1.k0) hfit hnum (gx_nb hg) hgb hag (Y := Y) (M := 2 * Q.s ^ (2 + 3 * S.P.σ))
    (b := L * (|C₁| + |Cρ|)) (g := gt S.P Q lam) (by rw [eB]; exact hb1.le) hlen hY hAe hA1 hx hgap (le_trans (by gcongr; linarith) hcap) hLC (gt_nn hD _) hleaf e 0 (by omega) (by omega) (0, 0, 0) Q lam Finset.univ (fun _ => 0) id ext
    (NdV.mono (nd_rootV hA hcp hQ hD hfl) (by simp)) hext
  refine le_trans ?_ G
  rw [EReal.coe_le_coe_iff, cs_all]
  have r1 := mul_le_mul_of_nonneg_left (rs_rootV (e := e) hS.exp hd hA (by linarith)) hLC
  have r2 : 0 ≤ 288 * Q.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log (Q.s ^ (-Cs))|) := by positivity
  linarith
end FH.QG.SH
