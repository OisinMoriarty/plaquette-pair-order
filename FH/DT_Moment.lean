/-
The part of D.9 used for D.10.3. Only the unrestricted law (event True)
is needed: GP controls its mass and D.10.2 covers the lost histories by a
separate union bound. The offset parameter records which placement lattices
are required. The crowded-cell threshold is min(1,C₀/2) times the old
threshold. At offset zero and C₀ ≥ 2 this follows from the original FH.D_9.
-/
import FH.DT_Mean
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
def numX (h : THist) : ℝ≥0∞ := er (h.2.length : ℝ)
def threshold (P : Params) (d : ℝ) : ℝ := min 1 (P.C₀/2) * d^(2*P.σ)
def crowdX (P : Params) (m : ℕ) (h : THist) : ℝ≥0∞ :=
  er (∑ x ∈ (cubeBox (m / b₀)).sites, ∑ k ∈ Finset.range m,
    if threshold P m < (cellMoves h x k : ℝ)
    then (cellMoves h x k : ℝ) * Real.log (cellMoves h x k) else 0)
def gapX (P : Params) (m : ℕ) (h : THist) : ℝ≥0∞ :=
  er (((cycGaps m (h.2.map (·.1))).map fun g => logp (qpr P m / g)).sum)

def rj (d : ℝ) (j : ℕ) : ℝ := d / 2^j
def trL (P : Params) (r : ℝ) (j : ℕ) (Q : Box) (lam : Record) : ℝ :=
  ∑ T ∈ tilesAt j, r^3 * hfun (flux P Q lam T / r^2)
def btL (P : Params) (r : ℝ) (j : ℕ) (Q : Box) (lam : Record) : ℝ :=
  ∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = true),
    if ¬ Mobile (T.sites Q) lam.whi ∨ P.h₀ * r^2 ≤ |(NP Q lam.whi T : ℝ) - P.ν * (T.sites Q).card|
    then r^3 else 0
def bsL (P : Params) (r : ℝ) (j : ℕ) (Q : Box) (lam : Record) : ℝ :=
  ∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = false),
    if Bad P P.h₀ Q lam T then r^3 else 0

def cutX (m : ℕ) (hm : 0 < m) (F : Box → Record → ℝ) : Test :=
  fun y h => er (F (cutBox m hm y) (cutRec m y h))

structure Moments (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (A' C : ℝ) : Prop where
  len : ZperF P Φ m w numX ≤ er (C * (m : ℝ)^3) * Zper P Φ m w
  crowd : ZperF P Φ m w (crowdX P m) ≤ er (C * (m : ℝ)^(2 * P.δ) * A') * Zper P Φ m w
  gap : ZperF P Φ m w (gapX P m) ≤ er (C * (m : ℝ)^(2 * P.δ) * A') * Zper P Φ m w
  tile : ∀ j ≤ lastLevel P.B m, let r := rj m j
    let d : ℝ := m
    mix P Φ m w o (cutX m hm (trL P r j)) ≤
      er (C * (r/d * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (btL P r j)) ≤
      er (C * (d^(3*P.δ) * (r/d) * A' + d^2 * r^P.σ)) * Zper P Φ m w ∧
    mix P Φ m w o (cutX m hm (bsL P r j)) ≤
      er (C * (1 + Real.log d)^2 * (d^(3*P.δ) * (r/d) * A' + d^(2+5*P.σ))) * Zper P Φ m w

/-- The three event-list moments and the three tile estimates of D.9, on the placement lattices in O. -/
def D9 (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst)
    (O : Site → Prop) (Ψ : State → ℕ → History → ℝ) : Prop :=
  ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
    SPrior_D A c S D → Tori G14 c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m →
    (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D, Real.sqrt (V3_D.sq w) ≤ 1 / 2 →
    ∀ A' : ℝ, C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (Zper S.P (Ψ S) m w) →
    ∀ o : Site, O o → Moments S.P (Ψ S) m hm w o A' C

variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Ψ : State → ℕ → History → ℝ}

theorem z_true {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {w : V3_D} :
    ZperF P Φ m w (FH.ind fun _ => True) = Zper P Φ m w := by
  rw [← ZperF_one]
  congr 1
  funext h
  simp [FH.ind]

theorem m_true {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m} {w : V3_D}
    (X : Box → Record → ℝ) :
    meanCut P Φ m hm w (fun _ => True) X = mix P Φ m w 0 (cutX m hm X) := by
  simp only [meanCut,mix,FH.ind,if_true,one_mul,add_zero,Prod.mk.eta]
  rfl

set_option maxHeartbeats 500000 in
theorem moments_zero {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m} {w : V3_D}
    {A' C : ℝ} (hc : 2 ≤ P.C₀) (h : D9Concl P Φ m hm w (fun _ => True) A' C) :
    Moments P Φ m hm w 0 A' C := by
  unfold D9Concl at h
  simp only [z_true,m_true] at h
  obtain ⟨l,s,g,t⟩ := h
  simp only [FH.ind,if_true,one_mul] at l s g
  refine ⟨?_,?_,?_,?_⟩
  · unfold numX; with_reducible exact l
  · unfold crowdX
    simp only [threshold,min_eq_left (show 1 ≤ P.C₀/2 by linarith),one_mul]
    with_reducible exact s
  · unfold gapX; with_reducible exact g
  · intro j hj
    specialize t j hj
    dsimp only [rj]
    unfold trL btL bsL
    with_reducible exact t

theorem d9_zero (hc : 2 ≤ P₀.C₀) (h : D_9 A P₀ c Ψ) :
    D9 A G14 P₀ c (fun o => o = 0) Ψ := by
  obtain ⟨C₁,h⟩ := h
  refine ⟨C₁,fun C₂ => ?_⟩
  obtain ⟨C,d₀,H⟩ := h C₂
  refine ⟨C,d₀,fun S D hs hp _ m hm hd hd₀ hl w hw A' a1 a2 low o ho => ?_⟩
  subst o
  exact moments_zero (by rw [hs.same.C₀]; exact hc) (H _ _ hs hp m hm hd hd₀ hl w hw _ A'
    (fun _ _ _ => MeasurableSet.const _) a1 a2 (by rw [z_true]; exact low))

end FH.DT
#print axioms FH.DT.d9_zero

