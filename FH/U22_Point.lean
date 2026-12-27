import FH.U22_Error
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

abbrev Prepared (Y : Fixd) (c : Case) (w : Wit) (β γ α B C M ε : ℝ) :=
  R12.Ready Y b₀ (FH.K.rkK b₀) c w (Y.d/2) (1/8) β γ α B C M ε

theorem point (h : Prepared Y₀ c w β γ α B C M ε)
    (z : Reach Y₀ c u) (x : w.Q.deep X₀ (Y₀.d*c.D))
    (t : 0 < τ) (s : Stage c u Y₀.d L (2^R.m))
    (hw : R12.Fits W₀ (cand ph X₀ u v₀) T) (hs : R12.Uses R W₀ r)
    (hl : h.law.sample.mean.live fl) (hc : R12.Clear (cand ph X₀ u v₀) w.G fl)
    (hv : v₀ ∈ cubeS (1/8) u) :
    let V := cand ph X₀ u v₀
    let p := W₀.index V
    p ∈ R12.anchors w.Q W₀.dir (2^R.m) R.a R.b ∧
      miss rule c w W₀ (2^R.m) τ T fl V ≤
        er ((τ*unit c)⁻¹ * error R (watch c w) W₀.dir (R12.radius Y₀ M) fl p) := by
  have y := s.room (ph:=ph) x hv
  have a : W₀.index (cand ph X₀ u v₀) ∈ R12.anchors w.Q W₀.dir (2^R.m) R.a R.b := by
    rw [hs.a,hs.b]
    exact R12.belongs hw y (by linarith [s.large,s.hi,s.width]) s.pos
  have p := R12.protect y (by linarith [h.room_lower])
  have b := mul_pos h.pos (pow_pos (R12.ratioK_pos h.fixed) 3)
  refine ⟨a,missed s.top t _ ?_⟩
  exact candidate hw (R12.wide s.large _ _ _) p hl hc h.law.honest
    (by linarith) (Nat.le_ceil _) (h.perturb p z.lower) (R12.safe _ _ _ _ _) a hs

#print axioms point
end FH.U22
