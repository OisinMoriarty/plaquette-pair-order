/-
C86Q_Wire. The three open inputs of `FH.RZ.NeedH13` in their FINAL form
(retained histories, `Q84.Field`).

STATUS: DEFINITIONS OF PROPOSITIONS ONLY. NeedH9, NeedExact, NeedField ARE INPUT.

  NeedH9     (H12) with δ₀ → 0, at the retained histories   [B86T_Clock*]
  NeedExact  LocalC, `Exact` with `ExactBounds`, and the ratio of the
             partition functions; M before F                [W13_, W13L_, W14_]
  NeedField  `Q84.Field` for the same path and book         [group C of H.13 (modules Q84_*, V84*)]

Pathwise statements hold for γ ∈ T d J = NP.General.chosen 0 d J (simple
clocks, no free pin), since `lcb` is available as TestBridge only. T has full
measure for the law of the path (`RQ.retained`).

Common to the three: W, the family of a couplings (one function of the point,
fixed before everything), and hor. The stage is N = Jd F q L, the time side
J = 2·L·n, β = D.τ·J, the constants c = cq cst F q, P = Pm' D F q μ m.
`Call` lists all that is known at a call site; every statement may use all of
it. Order of the parameters: c, Cβ, A; then M; then F; then Cs, e, r and the
threshold t (functions of Df, Λ, r₀, ε₀); then q; then L1; then ε, L, μ, m, n.
-/
import FH.C86Q_Law
import FH.RQ_Torus
import FH.Q84_Probe

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q.Wire
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open FH.W13.Repairs (LocalC)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.Q84 (Rates Field costs)

/-- the a couplings, one choice for each point -/
abbrev Coup (D : Local) (b : SBas D) := ∀ (ε : ℝ) (P : Params) (hor : Bool) (d : ℕ) [NeZero d], Couplings b ε hor d

/-- the retained histories: simple free clocks, no free pin -/
abbrev T (d J : ℕ) [NeZero d] [NeZero J] : Set (HB d J) := RiskH.NP.General.chosen 0 d J

/-- the zero-rate stage estimates at the retained histories -/
abbrev Early {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ A : ℝ) (N : ℕ) : Prop := RQ.EarlierT b ε P hor d J c R₀ A N

/-- `C86Q.H9w` at the retained histories -/
def H9T {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs δ₀ : ℝ) : Prop :=
  ∀ k < J, ∀ (i : Link d) (s t : ℝ), 0 ≤ s → s < t → t ≤ 1 → t - s ≤ 1/2 → ∀ (n : ℕ) (x : ℕ → ℝ), x 0 = s → x n = t →
    (∀ m < n, x m ≤ x (m+1)) → ∀ γ ∈ T d J, ∀ G z,
      Interface.oneEvent d ((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary n x i).O q h₂ k)
        ((Wins.vary n x i).V q h₂ k) N).on {z} γ G) Finset.univ ≤ FH.HR.varpi Cs (1/2) c.ν δ₀ R₀ (t-s)

/-- `C86Q.Rest` with (H12) at the retained histories -/
structure RestT {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (Cs e M η : ℝ) : Prop where
  local_ : LocalC q
  h9 : H9T b ε P hor d J c R₀ N q h₂ Cs e
  exact_ : ∀ k < J, ∃ X : FH.HR.D84P.Responses d,
    Exact b ε hor d q h₂ P J c R₀ N k η X ∧ FH.HR.D84P.ExactBounds X M
  eta : η ≤ (Nn d ^ 40)⁻¹

/-- the weighted sums of (H8) for a mass f of the functions of the torus
potential. This is all that `Law` needs of the book. -/
def Sums {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) (f : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) : Prop :=
  ∀ (k i : ℕ) (z : RC d J) (S : Finset (Interface.scalN b ε P hor d J c R₀ N).ι),
    FH.B86T.Large (FH.B86T.jetC c.Cv k) (67+9+k) c.ν R₀ →
    (∀ a ∈ S, i ≤ (Interface.scalN b ε P hor d J c R₀ N).gen a ∧ z ∈ (Interface.scalN b ε P hor d J c R₀ N).sup a) →
    ∑ a ∈ S, (1 + (pmC d J P hor).diam ((Interface.scalN b ε P hor d J c R₀ N).sup a))^k * f a ≤
      FH.HR.dlt (FH.B86T.jetC c.Cv k) 67 c.ν c.ϱ R₀ i k

variable [FHGR.U.Item3] {D : Local}

/-- What is known at a call site of `h13`. -/
structure Call (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) (F : Fix3) (c₀ Cβ A : ℝ)
    (q : Par) (L : ℕ) [NeZero L] (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] : Prop where
  even : Even L
  four : 4 ≤ L
  pos : 0 < n
  mu : |μ| ≤ 1
  ini : InI (CY.source b cst) F q L μ
  sub : FHG.Sub (CY.source b cst) q.ε μ m
  top : FH.T.U.TopWithLC rk (CY.source b cst) F q μ m L
  pot : FHGR.U.PotOkM q.ε₀ (FHG.Pref (CY.source b cst) F q μ L)
  range : BLow L (D.τ * (2*L*n)) ∨ BHigh c₀ Cβ L (D.τ * (2*L*n))
  stage : 0 < Jd F q L
  size : ∀ i < Jd F q L, 200 * FHG.Rj F q i ≤ L
  cstOk : (cq cst F q).Ok
  rate : (cq cst F q).ν = F.νt
  early : Early b q.ε (Pm' D F q μ m) hor L (2*L*n) (cq cst F q) q.R₀ A (Jd F q L)

omit [FHGR.U.Item3] in
theorem le2 {L : ℕ} (h : 4 ≤ L) : 2 ≤ L := by omega

/-- the path of the point -/
abbrev pathC (b : SBas D) (cst : CstF) (hor : Bool) (W : Coup D b) (F : Fix3) (q : Par) (L : ℕ) [NeZero L]
    (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] (h₂ : 2 ≤ L) : HR.Path L :=
  path b q.ε (Pm' D F q μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) (W q.ε (Pm' D F q μ m) hor L) h₂

/-- the normalization of the point -/
abbrev Zc (b : SBas D) (cst : CstF) (hor : Bool) (F : Fix3) (q : Par) (L : ℕ) [NeZero L]
    (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] : ℝ :=
  Interface.Zeff b q.ε (Pm' D F q μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)

/-- **INPUT 1.** (H12) for the three channels of one bond, with a rate e → 0. -/
def NeedH9 (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) (W : Coup D b) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
      ∃ (Cs : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : Thr),
        (∀ Df Λ r₀ ε₀, 0 < Cs Df Λ r₀ ε₀) ∧ (∀ Df Λ r₀ ε₀, Tendsto (e Df Λ r₀ ε₀) atTop (𝓝 0)) ∧
        ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
          ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
            (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
            H9T b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)
              (W ε (Pm' D F { q with ε := ε } μ m) hor L) (le2 h.four) (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀)

/-- What the operator side gives at one point; η = |Λ|^-40. `ratio` does not
follow from `Exact`, whose jet Z is not tied to the partition function; it is
`V84Z.ratio` for the jet `zex`. -/
structure ExactAt (b : SBas D) (cst : CstF) (hor : Bool) (W : Coup D b) (F : Fix3) (q : Par) (L : ℕ) [NeZero L]
    (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] (h₂ : 2 ≤ L) (M : ℝ) : Prop where
  local_ : LocalC (W q.ε (Pm' D F q μ m) hor L)
  exact_ : ∀ k < 2*L*n, ∃ X : FH.HR.D84P.Responses L,
    Exact b q.ε hor L (W q.ε (Pm' D F q μ m) hor L) h₂ (Pm' D F q μ m) (2*L*n) (cq cst F q) q.R₀ (Jd F q L) k
      (Nn L ^ 40)⁻¹ X ∧ FH.HR.D84P.ExactBounds X M
  ratio : |pf (D.τ * (2*L*n)) (two (Hmu D L q.ε μ)) / Zc b cst hor F q L μ m n - 1| ≤ (Nn L ^ 40)⁻¹

/-- **INPUT 2.** M is microscopic: it is fixed before F. -/
def NeedExact (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) (W : Coup D b) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∃ M : ℝ, 2 ≤ M ∧
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr,
      ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
        ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
          (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
          ExactAt b cst hor W F { q with ε := ε } L μ m n (le2 h.four) M

/-- **INPUT 3.** The field identities on the SAME path and normalization.
Given: M (of NeedExact), Cs and e (of NeedH9). Chosen: the other constants of
`Rates`, before R₀; at the point the masses f of the book, with the sums (H8),
and the events ev, both before a, u, g, d. The link between f and the path
(which jets f bounds, and in which norm) is therefore inside this proposition:
`Law` does not contain it. Existing suppliers of f: `RQ.h8T` (one readout),
`V84K.LocalH8` (localized norm, open). The premise `Law` holds for every such f. -/
def NeedField (hD : D.Good) (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) (W : Coup D b) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∀ (M : ℝ) (hM : 0 ≤ M), 2 ≤ M →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
      ∀ (Cs : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
        (∀ Df Λ r₀ ε₀, 0 < Cs Df Λ r₀ ε₀) → (∀ Df Λ r₀ ε₀, Tendsto (e Df Λ r₀ ε₀) atTop (𝓝 0)) →
        ∃ (r : ℝ → ℝ → ℝ → ℝ → Rates) (t : Thr),
          (∀ Df Λ r₀ ε₀, (r Df Λ r₀ ε₀).Cs = Cs Df Λ r₀ ε₀ ∧ (r Df Λ r₀ ε₀).cs = 1/2 ∧ 3 ≤ (r Df Λ r₀ ε₀).shifts) ∧
          ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
            ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
              (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
              let P := Pm' D F { q with ε := ε } μ m
              let c := cq cst F q
              let Q := pathC b cst hor W F { q with ε := ε } L μ m n (le2 h.four)
              let p : FH.HR.Pt := ⟨q.R₀, ε, L, D.τ * (2*L*n), μ⟩
              RestT b ε P hor L (2*L*n) c q.R₀ (Jd F q L) (W ε P hor L) (le2 h.four)
                (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) M (Nn L ^ 40)⁻¹ →
              let ν := Interface.scalN b ε P hor L (2*L*n) c q.R₀ (Jd F q L)
              let U : FH.J86.E.Shifts (2*L*n) := FH.J86.E.nearby (2*L*n)
              let B (f : ν.ι → ℝ) (hf : ∀ a, 0 ≤ f a) : FH.J86.Book L (2*L*n) (Lab' b ε P hor L (2*L*n) c q.R₀ (Jd F q L)) := book f hf
              (∀ f hf, Sums b ε P hor L (2*L*n) c q.R₀ (Jd F q L) f →
                FH.Q84.Law D p Q (B f hf) U M F.νt (small c (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) q.R₀) (Nn L ^ 40)⁻¹ (r q.Df q.Λ q.r₀ q.ε₀)) →
              ∃ (f : ν.ι → ℝ) (hf : ∀ a, 0 ≤ f a) (ι : Type) (ev : FH.J86S.Events Q ι),
                Sums b ε P hor L (2*L*n) c q.R₀ (Jd F q L) f ∧
                ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ g : HI.Link L → HI.Site L → ℝ, FH.Q84M.PartOf HY.prof a u g →
                  ∀ d : HI.Link L → ℝ, (∀ i, |d i| ≤ (Nn L)^5) →
                    Field D p Q (B f hf) U ev g d (costs D hD hM F.νt (r q.Df q.Λ q.r₀ q.ε₀))
                      (pf (D.τ * (2*L*n)) (two (Hmu D L ε μ)) / Zc b cst hor F { q with ε := ε } L μ m n)

end FH.C86Q.Wire
