import FH.U22_Point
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

def norm (Y₀ : Fixd) (c : Case) (τ A : ℝ) :=
  R12.spread (R12.ratioK Y₀) (1/8) / c.D^3 * ((τ*unit c)⁻¹*A)

def rawBill (R : Patch) (H : Observer) (o : Fin 3) (L : ℕ) (fl : FreeList) :=
  ∑ p ∈ R12.anchors H.Q o (2^R.m) R.a R.b, error R H o L fl p

theorem collect (h : Prepared Y₀ c w β γ α B C M ε)
    (z : Reach Y₀ c u) (x : w.Q.deep X₀ (Y₀.d*c.D))
    (t : 0 < τ) (s : Stage c u Y₀.d L (2^R.m))
    (hw : ∀ v, R12.Fits W₀ (cand ph X₀ u v) T) (hs : R12.Uses R W₀ r)
    (y : Paid h.law.sample.mean (rawBill R (watch c w) W₀.dir (R12.radius Y₀ M)) A) :
    R12.Charged h.law.sample.mean (1/8) u
      (fun fl v => miss rule c w W₀ (2^R.m) τ T fl (cand ph X₀ u v)) (norm Y₀ c τ A) := by
  have p := unit_pos s.top
  have i := R12.ratioK_pos h.fixed
  have a := R12.spread_pos i (by norm_num : (0:ℝ) < 1/8)
  have b := s.top
  refine R12.Charged.from_paid ((y.mul (by positivity : 0 ≤ (τ*unit c)⁻¹)).mul
    (by positivity : 0 ≤ R12.spread (R12.ratioK Y₀) (1/8) / c.D^3)) ?_
  intro fl hl
  simp only [rawBill,Finset.mul_sum (a:=(τ*unit c)⁻¹)]
  refine R12.scatter i (by norm_num : (0:ℝ) < 1/8) le_rfl s.top z.lower
    W₀ X₀ ph _ (fun p => mul_nonneg (by positivity) (error_nn _ _ _ _ fl p)) ?_
  filter_upwards [R12.clear_ae w.G fl ph X₀ u s.base] with v hv j
  exact point h z x t s (hw v) hs hl hv j

#print axioms collect
end FH.U22
