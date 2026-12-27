/-
The local price from assertion (Fa) of `Loc7`, for the actual constants, and
the contraction of one admitted cut by the induction hypothesis.
-/
import FH.P84T_Word
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.QG.SH.MF
open FH.RiskF (expE)
open FH.P84R (expW paid)
open FH.P84A (Offset)
open FHG (Fld Fix3 Par Model prm Hof Jd)
open FHGR.U (Adm3 Loc7)

/-- the skew field costs less than the slack of the charge: `δ < γ` -/
theorem field_slack [FHGR.U.Item3] {F : Fix3} (h : Adm3 F) (Cy : ℝ) :
    ∃ d0 : ℕ, 1 ≤ d0 ∧ ∀ d : ℕ, d0 ≤ d → ∀ y : Fld, y.nm ≤ Cy * (d:ℝ)^(-F.γ) →
      ∀ u : ℝ, 0 < u → u ≤ d → 3*|y.vec 2| ≤ u^(-F.X.P₀.δ) := by
  have x := h.x
  have δ0 : 0 ≤ F.X.P₀.δ := by have := x.g11.1; unfold Params.δ; linarith
  have κ0 : 0 < F.X.κ₁ := by have := x.g5.1; have := x.g11; linarith
  have gap : F.X.P₀.δ < F.X.P₀.γ := by have := mul_pos κ0 x.g12.1; have := x.g6; linarith
  have t := FH.small_pow (show -F.X.P₀.γ < -F.X.P₀.δ by linarith) (3*Cy) one_pos
  obtain ⟨D,hD⟩ := eventually_atTop.mp t
  refine ⟨max 1 ⌈D⌉₊,le_max_left _ _,fun d hd y b u hu ud => ?_⟩
  have e := hD d ((Nat.le_ceil D).trans (by exact_mod_cast (le_max_right _ _).trans hd))
  rw [one_mul] at e
  have v : |y.vec 2| ≤ y.nm := by
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    change y.v^2 ≤ _
    nlinarith [sq_nonneg y.b1,sq_nonneg y.b2,sq_nonneg y.s]
  have m := Real.rpow_le_rpow_of_nonpos hu ud (neg_nonpos.mpr δ0)
  change y.nm ≤ Cy*(d:ℝ)^(-F.X.P₀.γ) at b
  linarith

variable {F : Fix3} {q : Par} {μ m g Clow C' u : ℝ} {k : ℕ} {y : Fld} {M : Model}
  {Q : Box} {G : FHG.Graph} {Fi : List FHG.Flag} {e : FHG.Flag} {d J : ℕ} {G₀ : FHG.Graph}

/-- (Fa) is a local price, with open exterior. -/
theorem price_flag (h : Loc7 actual M F q Clow C' μ m k y g u)
    (c : Q.IsCube) (s : Q.s = u) (lo : 3/2*q.Df ≤ u)
    (gr : FHGR.U.GraphOk Q G)
    (charge : ∀ i, q.Λ+1-u^(-F.X.P₀.δ) ≤ (G.edge i).charge)
    (fl : FHG.FlagsOk (prm M F q μ m) q.r₀ u Q Fi) (law : ∑' ph, e.law ph = 1)
    (deep : Q.gdeep e.x (F.X.d*u)) (B : (F.X.P₀.B:ℝ) ≤ e.r)
    (r₁ : F.X.P₀.K*e.r ≤ u) (r₂ : u ≤ 2*F.X.P₀.K^2*e.r)
    (near : ∀ r : Record, Admitted (prm M F q μ m) (Hof g) Q r →
      r.caps.Perm (FHG.capsOf actual Q G) → FHG.CapsNear Q r) :
    LocalPrice (prm M F q μ m) (Hof g) g y (M.pref F q μ k y g) Q G Fi (some e)
      (expE (-(1/2*u^(-F.X.P₀.δ)*TT (prm M F q μ m) (Hof g) u))) := by
  intro r a p
  exact (h Q r .open_ c s ⟨a,near r a p⟩ trivial).1 lo G Fi e p gr gr.base charge fl law deep B r₁ r₂

/-- the actual ranking puts admitted caps near their faces -/
theorem caps_near (P : Params) (H : ℝ≥0∞) (gr : FHGR.U.GraphOk Q G) :
    ∀ r : Record, Admitted P H Q r → r.caps.Perm (FHG.capsOf actual Q G) → FHG.CapsNear Q r := by
  intro r a p
  exact FH.W.capsNear_of (FH.W.rankOk_of (K.rkK_ok b₀)) ((FH.T.graphOk_iff _ _).1 gr.toGraphOk)
    ((FH.T.capBase_iff _).1 gr.base) a.2.2.1.2.1 (by rwa [FH.T.capsOf_eq])

/-- the cutting fee and a dropped premium `L u²` are paid by half the gain -/
theorem saving {P : Params} {H : ℝ≥0∞} {r : Record} {A : Fold d J G₀} {W : Window G₀} {L Cs C4 : ℝ}
    (a : Admitted P H Q r) (p : r.caps.Perm (FHG.capsOf actual Q (Cut.localG A W)))
    (h : Q.IsCube) (s : Q.s = u) (hσ : 0 < P.σ) (hg : 50*P.σ < 1-2*P.γ) (hL : 0 ≤ L)
    (cash : RiskF.Budget P Cs C4 (2*L+1000) u) :
    expE (6*chargesT A W Q + L*u^2) * expE (-(1/2*u^(-P.δ)*TT P H u)) ≤ paid u := by
  let c : Case := ⟨P,0,0,0,H,H,fun _ _ _ => 0,0⟩
  have hu : 1 ≤ u := by linarith [cash.low]
  have k := RiskF.cap_test (c:=c) a
  change (r.caps.length:ℝ) ≤ Q.s^(2+3*P.σ) at k
  rw [s,p.length_eq] at k
  have w := RiskF.square_fee h s cash.low
  have i : u^2 ≤ u^(2+3*P.σ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  have t := cash.test
  have z := RiskF.low_amp (c:=c) hu hσ hg
  change u^(2+49*P.σ) ≤ u^(-P.δ)*TT P H u at z
  rw [← RiskF.expE_add]
  refine RiskF.expE_le ?_
  have b : (chargesT A W Q:ℝ) ≤ 49*u^(2+3*P.σ) := by
    unfold chargesT; push_cast; linarith
  have l := mul_le_mul_of_nonneg_left i hL
  have n : 0 ≤ u^(2+3*P.σ) := (sq_nonneg u).trans i
  nlinarith

namespace Arena
variable {c : Arena} {x : V3} {u : ℝ} {Q : Box} {ε κ cost : ℝ}
  {e : Option FHG.Flag} {Fo : List FHG.Flag} {Fi : List (Offset × FHG.Flag)} {q B : ℝ≥0∞}

/-- one admitted cut, priced and rejoined, with the induction hypothesis -/
theorem contracted (p : Opened c x u Q) (O : Soft ε c.Φ) (m : K.PMeas c.Φ)
    (a : Priced p e Fi Fo cost κ q) (small : expE κ * q ≤ paid u)
    (ih : (p.remainder Fo cost).total none ≤ B) :
    c.single e x u Q ≤ paid u * B :=
  (p.reassemble m (word_bound p O m a)).trans (mul_le_mul' small ih)

/-- the induction measure drops in the number of edges as soon as one is inside -/
theorem edges_drop (p : Opened c x u Q) (h : 0 < FHG.nFull Q (c.localGraph x u)) :
    p.valid.toCut.after.graph.E < c.G.E := by
  have t := p.valid.toCut.count
  change _ + FHG.nFull Q (c.localGraph x u) = _ at t
  omega

/-- charges are free labels: a constant charge turns the bill into one count -/
theorem flat_charge {t : ℝ} (h : ∀ i, (c.G.edge i).charge = t) :
    fullCharge Q (c.localGraph x u) = t * FHG.nFull Q (c.localGraph x u) := by
  have k (i) : ((c.localGraph x u).edge i).charge = t := h _
  unfold fullCharge FHG.nFull
  simp only [k,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring
end Arena

#print axioms field_slack
#print axioms price_flag
#print axioms caps_near
#print axioms saving
#print axioms Arena.contracted
#print axioms Arena.edges_drop
#print axioms Arena.flat_charge
end P84T
