/-
Two intermediate statements for Theorem C.13. For the cube compare the rates before changing field. For G.16 the comparison uses the same nonzero field and a lower pin rate on the reference side.
-/
import FH.X_GB
import FH.X_G7
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FHG FHGR.U FHGR.U.W FHGR.U.X
variable [Item3]

def Rate7 (rk : FHG.RankRule) (M : Model) : Prop := ∃ C > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ C17c Clow CK : ℝ, (1 / FHG.cstar F.X.P₀) ^ (1 / F.ξ) ≤ CK → ∃ t : Thr, ∀ Cy > 0, ∃ d0 : ℕ, ∀ q : Par, q.Ok F t →
  ∀ μ m d g y j u, d0 ≤ d → FHGR.U.X.Dat7 rk M F q s₀ C17c CK Clow Cy μ m d g y j u → 3 / 2 * q.Df ≤ u → FHG.cstar F.X.P₀ * u ^ F.ξ ≤ Real.log (1 / g) →
  FHGR.U.LocAt M F q rk μ m u → ∀ (Q : Box) (lam : Record) (ext : FHG.ExtM), Q.IsCube → Q.s = u → FHG.Adm (prm M F q μ m) (Hof g) Q lam → ExtOk ext Q lam →
  ∀ (mk : FHG.Marks) (pres : List Timed) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
  ((mk = [] ∧ pres = lam.timed) ∨
    ∃ G : FHG.Graph, FHG.GraphOk Q G ∧ mk = G.marks ∧ pres = FHG.presG Q lam G) →
  ts ∈ simplex Q n → (∀ i, ∀ a ∈ pres, ts i ≠ a.t) → (∀ i, (ev i).ok Q.sites) →
  (∃ v, run (allActs pres ts ev) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) →
  let H : History := ⟨lam.wlo,allActs pres ts ev⟩
  |FHG.PhiOnM (M.pref F q μ j FHG.Fld.zero g) Q ext mk H - FHG.PhiOnM (Pref M F q μ u) Q ext mk H| ≤
    ((FHG.nPins ⟨n,ts,ev⟩ + (pres.filter Timed.pin).length : ℕ) : ℝ) + C * (u^2 + 1)

def Rate16 (rk : FHG.RankRule) (M : Model) : Prop :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∀ CK > 0,
  ∃ t : Thr, ∀ Cy > 0, ∃ C > 0, ∃ D₀ : ℝ, ∀ q : Par, q.Ok F t →
  ∀ (μ m D : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D₀ ≤ D → D/2 ≤ d → (d:ℝ) ≤ D →
  FHG.n3 b ≤ Cy * D^(-F.γ) → FHGR.U.Hyp9 rk M F q s₀ CK μ m d d →
  FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) → FHGR.U.PotOkM q.ε₀ (Pref M F q μ d) →
  FHG.Zper (prm M F q μ m) (Real.exp (-(2*(d:ℝ)^F.κs))) (FHG.Fld.of b) (Pref M F q μ D) d d ≤
    FHG.er (Real.exp (C*D^2)) * ZPhi M F q μ m d d (FHG.Fld.of b) (wd F d)

end FH.RS16
