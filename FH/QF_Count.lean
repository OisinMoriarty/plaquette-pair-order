/-
The sharp lateral count in the R7 version of InhPorts, at every scale.
Inner faces have two units of slack in the elementary bound and may use
the crude gap B-257. Outer faces use QF_Wide instead.
-/
import FH.QF_Wide
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
structure InhSharp (P : Params) (Cm a : ℝ) (Q : Box) (lam : Record) : Prop where
  wf : WellFormed Q lam
  half : ∀ b ∈ lam.acts, b.kind = .half
  net : netCount Q lam = 0
  par : netParity Q lam = 0
  fl : ∀ T ∈ allTiles P.B Q, |flux P Q lam T| ≤ a * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  cnt : ∀ T ∈ allTiles P.B Q, T.f.temporal = false →
    (KP Q lam T : ℝ) ≤ (a + 6 * ((P.B : ℝ) ^ 2)⁻¹) * T.width Q ^ 2 + Cm * (1 + T.width Q * Real.log (2 + T.width Q))
  mob : ∀ T ∈ allTiles P.B Q, Cm ≤ T.width Q → T.f.temporal = true → Mobile (T.sites Q) (if T.f = .tlo then lam.wlo else lam.whi)
  plane : ∀ b ∈ lam.acts, ∀ k ≤ 2 ^ lastLevel P.B Q.s, Q.s ^ (-Cm) ≤ |b.t - tplane Q (lastLevel P.B Q.s) k|
  site : lam.acts.Pairwise fun b b' => b.u.x = b'.u.x → Q.s ^ (-Cm) ≤ |b.t - b'.t|

theorem cnt_num {B x U κ : ℝ} (B8 : 8192 ≤ B) (hx : 0 ≤ x) (U0 : 0 ≤ U) (U1 : U ≤ 1) (k0 : 0 ≤ κ) :
    (U+4) * ((x/(B-257)+2)*(x/(B-257)+2)) ≤
    (U+6) * (((x+κ)/B+2)*((x+κ)/B+2)) := by
  have b : 0 < B := by linarith
  have d : 0 < B-257 := by linarith
  have y : 0 ≤ (x+κ)/B := by positivity
  have e : x/(B-257) ≤ 11/10 * ((x+κ)/B) := by
    rw [← mul_div_assoc, div_le_div_iff₀ d b]
    nlinarith [mul_le_mul_of_nonneg_right B8 hx, mul_nonneg k0 d.le]
  have f : x/(B-257)+2 ≤ 11/10 * ((x+κ)/B+2) := by linarith
  calc _ ≤ (U+4) * ((11/10 * ((x+κ)/B+2))*(11/10 * ((x+κ)/B+2))) := by gcongr
    _ = ((U+4) * (11/10)^2) * (((x+κ)/B+2)*((x+κ)/B+2)) := by ring
    _ ≤ _ := by gcongr; linarith

variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev} {P : Params} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {v : Face → ℝ} {κ r : ℝ} {J : ℕ}
variable (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) (hO : (D.V ph sd i).OnLattice)
include S hi hO
theorem Sup.cntSharp {U Fm : ℝ} (F0 : 0 ≤ Fm) (hb : Fb D.G.M F Fm)
    (hU : ∀ f, |v f| * r ^ 2 ≤ U) (hU' : Fm / D.G.R ^ 2 ≤ U)
    (U1 : U ≤ 1) (B8 : (8192:ℝ) ≤ P.B) (bdiv : b₀ ∣ P.B) (br : (P.B:ℝ) ≤ r) (bl : (P.B:ℝ)-257 ≤ ℓ)
    {f : Face} (hf : f.temporal = false) {jj a b : ℕ} (ha : a < 2 ^ jj) (hb' : b < 2 ^ jj) {x : ℝ}
    (hn : pl1 (D.V ph sd i) f jj (a + 1) - pl1 (D.V ph sd i) f jj a ≤ x)
    (hm : pl2 (D.V ph sd i) f jj (b + 1) - pl2 (D.V ph sd i) f jj b ≤ x) :
    (KP (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩ : ℝ) ≤
      (U+6) * (((x+κ)/P.B+2)*((x+κ)/P.B+2)) := by
  classical
  have m1 := (pls hO f jj a).1; have m2 := (pls hO f jj b).2
  have U0 : 0 ≤ U := le_trans (by positivity) hU'
  have k0 := S.nq.k0
  have bp : (0:ℝ) < P.B := by linarith
  have bpos : 0 < P.B := by exact_mod_cast bp
  have l0 : (0:ℝ) < P.B-257 := by linarith
  have x0 : 0 ≤ x := by linarith
  have inner : ∀ y : ℝ, 0 ≤ y → y ≤ x → y/ℓ + 2 ≤ x/(P.B-257)+2 := fun y h1 h2 => by gcongr
  have outer : ∀ y : ℝ, y ≤ x → (y+κ)/P.B + 2 ≤ (x+κ)/P.B+2 := fun y h => by gcongr
  have kp : KP (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩ = ((onTile (D.V ph sd i) (rr D ph sd lam W L i) ⟨f, jj, a, b⟩).map fun _ => 1).sum := by
    unfold KP; simp
  rw [kp]
  obtain ⟨d, j, rfl⟩ := face_Fc hf
  by_cases hp : Inn D i d j
  · rw [on_inn S.G S.Fa S.T S.L S.R hi hp (fun _ => 1), Finset.sum_const, smul_eq_mul, mul_one]
    refine (inn_bd S.G S.Fa S.FD hi hp F0 hb S.T m1 m2 (inner _ (by linarith) hn) (inner _ (by linarith) hm)).2.trans ?_
    exact le_trans (mul_le_mul_of_nonneg_right (add_le_add_right hU' _) (by positivity)) (cnt_num B8 x0 U0 U1 k0)
  · rw [on_out S.G S.Fa S.T S.L S.R hi hO hp (fun _ => 1) ha hb', Finset.sum_const, smul_eq_mul, mul_one]
    have R := ri_lat S.nq S.J S.reg hf
    have W := S.nq.span bpos bdiv br (QG.Fc d j)
    refine (rect_cnt_span W.1 W.2 bp k0 R.1.gA R.1.gC R.1.hp R.2 (by positivity) m1 m2 (outer _ hn) (outer _ hm)).trans ?_
    gcongr; exact hU _
end FH.QF
#print axioms FH.QF.Sup.cntSharp
