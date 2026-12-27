import FH.U22_Terms
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}

theorem paid (h : Prepared Y₀ c w β γ α B C M ε)
    (p : 0 < q₀) (a : 0 < CA) (z : w.A c γ ≤ CA*c.T)
    (s : c.H = ⊤ ∨ β = q₀*c.a*c.D) (o : Fin 3) (r : R.r ≤ 2*c.D) :
    Paid h.law.sample.mean (rawBill R (watch c w) o (R12.radius Y₀ M))
      (total (factors Y₀ α B C M ε q₀ CA) c R) := by
  have y := R12.anchors_card h.cubes.1 h.cubes.2 h.law.large o (2^R.m) R.a R.b
  exact remainder h.law.honest (prepared_data h r y o z)
    (prepared_pins h p a z s) h.law.money h.law.low h.law.high y _

theorem actual (h : Prepared Y₀ c w β γ α B C M ε)
    (p : 0 < q₀) (a : 0 < CA) (q : w.A c γ ≤ CA*c.T)
    (hh : c.H = ⊤ ∨ β = q₀*c.a*c.D) (z : Reach Y₀ c u)
    (x : w.Q.deep X₀ (Y₀.d*c.D)) (t : 0 < τ) (s : Stage c u Y₀.d L (2^R.m))
    (hw : ∀ v, R12.Fits W₀ (cand ph X₀ u v) T) (hs : R12.Uses R W₀ r)
    (r' : R.r ≤ 2*c.D) :
    R12.Charged h.law.sample.mean (1/8) u
      (fun fl v => miss rule c w W₀ (2^R.m) τ T fl (cand ph X₀ u v))
      (norm Y₀ c τ (total (factors Y₀ α B C M ε q₀ CA) c R)) :=
  collect h z x t s hw hs (paid h p a q hh _ r')

#print axioms actual
end FH.U22
