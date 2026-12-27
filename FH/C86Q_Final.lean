/-
C86Q_Final. The three open inputs of `FH.RZ.NeedH13` in their final form
. They replace NeedH9, NeedExact, NeedField of
FH/C86Q_Wire.lean; `Call`, `Zc`, `H9T`, `RestT`, `Sums` are those of that file.

STATUS: DEFINITIONS OF PROPOSITIONS ONLY. NeedH9, NeedExact, NeedField ARE INPUT.

  NeedH9     (H12) with δ₀ → 0, at the retained histories
  NeedExact  `Exact` with `ExactBounds`, and the ratio of the partition
             functions; M before F
  NeedField  `Q84.Field` for the same path and book

Changes: the a couplings are the concrete `W14.coupA` (its LocalC is proved,
`W14.coupA_local`); the premise of NeedField is `Q84.LawA` (C86Q_TAssembly),
which `TT.law_T` proves for every f with the sums (H8).
`...U`: the same for all constants, with the premises of `RZ.NeedH13`.
-/
import FH.C86Q_Wire
import FH.C86Q_TAssembly
import FH.W14_Couple
import FH.RZ_Close

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
noncomputable section
namespace FH.C86Q.Final
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86P.Physical
open FH.C86Q.Wire (Call Zc le2 H9T RestT Sums)
open FH.W14 (coupA)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI Jd)
open FH.Q84 (Rates Field costs)

variable [FHGR.U.Item3] {D : Local}

/-- the path of the point -/
abbrev pathA (b : SBas D) (cst : CstF) (hor : Bool) (F : Fix3) (q : Par) (L : ℕ) [NeZero L]
    (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] (h₂ : 2 ≤ L) : HR.Path L :=
  path b q.ε (Pm' D F q μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L) (coupA b q.ε hor L h₂) h₂

/-- **INPUT 1.** (H12) for the three channels of one bond, with a rate e → 0. -/
def NeedH9 (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A →
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ →
      ∃ (Cs : ℝ → ℝ → ℝ → ℝ → ℝ) (e : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t : Thr),
        (∀ Df Λ r₀ ε₀, 0 < Cs Df Λ r₀ ε₀) ∧ (∀ Df Λ r₀ ε₀, Tendsto (e Df Λ r₀ ε₀) atTop (𝓝 0)) ∧
        ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
          ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
            (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
            H9T b ε (Pm' D F { q with ε := ε } μ m) hor L (2*L*n) (cq cst F q) q.R₀ (Jd F q L)
              (coupA b ε hor L (le2 h.four)) (le2 h.four) (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀)

/-- What the operator side gives at one point; η = |Λ|^-40. `ratio` does not
follow from `Exact`, whose jet Z is not tied to the partition function; it is
`V84Z.ratio` for the jet `zex`. -/
structure ExactAt (b : SBas D) (cst : CstF) (hor : Bool) (F : Fix3) (q : Par) (L : ℕ) [NeZero L]
    (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)] (h₂ : 2 ≤ L) (M : ℝ) : Prop where
  exact_ : ∀ k < 2*L*n, ∃ X : FH.HR.D84P.Responses L,
    Exact b q.ε hor L (coupA b q.ε hor L h₂) h₂ (Pm' D F q μ m) (2*L*n) (cq cst F q) q.R₀ (Jd F q L) k
      (Nn L ^ 40)⁻¹ X ∧ FH.HR.D84P.ExactBounds X M
  ratio : |pf (D.τ * (2*L*n)) (two (Hmu D L q.ε μ)) / Zc b cst hor F q L μ m n - 1| ≤ (Nn L ^ 40)⁻¹

/-- **INPUT 2.** M is microscopic: it is fixed before F. -/
def NeedExact (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
  ∀ c₀ Cβ : ℝ, 0 < c₀ → c₀ < Cβ → ∀ A : ℝ, 0 ≤ A → ∃ M : ℝ, 2 ≤ M ∧
    ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∃ t : Thr,
      ∀ q : Par, ∃ L1 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
        ∀ (L : ℕ) [NeZero L], L1 ≤ L → ∀ (μ m : ℝ) (n : ℕ) [NeZero (2*L*n)]
          (h : Call rk b cst hor F c₀ Cβ A { q with ε := ε } L μ m n),
          ExactAt b cst hor F { q with ε := ε } L μ m n (le2 h.four) M

/-- **INPUT 3.** The field identities on the SAME path and normalization.
Given: M (of NeedExact), Cs and e (of NeedH9). Chosen: the other constants of
`Rates`, before R₀; at the point the masses f of the book, with the sums (H8),
and the events ev, both before a, u, g, d. The link between f and the path
(which jets f bounds, and in which norm) is therefore inside this proposition:
`Law` does not contain it. Existing suppliers of f: `RQ.h8T` (one readout),
`V84K.LocalH8` (localized norm, open). The premise `Law` holds for every such f. -/
def NeedField (hD : D.Good) (rk : FHG.RankRule) (b : SBas D) (cst : CstF) (hor : Bool) : Prop :=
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
              let Q := pathA b cst hor F { q with ε := ε } L μ m n (le2 h.four)
              let p : FH.HR.Pt := ⟨q.R₀, ε, L, D.τ * (2*L*n), μ⟩
              RestT b ε P hor L (2*L*n) c q.R₀ (Jd F q L) (coupA b ε hor L (le2 h.four)) (le2 h.four)
                (Cs q.Df q.Λ q.r₀ q.ε₀) (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) M (Nn L ^ 40)⁻¹ →
              let ν := Interface.scalN b ε P hor L (2*L*n) c q.R₀ (Jd F q L)
              let U : FH.J86.E.Shifts (2*L*n) := FH.J86.E.nearby (2*L*n)
              let B (f : ν.ι → ℝ) (hf : ∀ a, 0 ≤ f a) : FH.J86.Book L (2*L*n) (Lab' b ε P hor L (2*L*n) c q.R₀ (Jd F q L)) := book f hf
              (∀ f hf, Sums b ε P hor L (2*L*n) c q.R₀ (Jd F q L) f →
                FH.Q84.LawA D p Q (B f hf) U M F.νt (small c (e q.Df q.Λ q.r₀ q.ε₀ q.R₀) q.R₀) (Nn L ^ 40)⁻¹ (r q.Df q.Λ q.r₀ q.ε₀)) →
              ∃ (f : ν.ι → ℝ) (hf : ∀ a, 0 ≤ f a) (ι : Type) (ev : FH.J86S.Events Q ι),
                Sums b ε P hor L (2*L*n) c q.R₀ (Jd F q L) f ∧
                ∀ (a : HI.Site L) (u : ℝ), PU a u → ∀ g : HI.Link L → HI.Site L → ℝ, FH.Q84M.PartOf HY.prof a u g →
                  ∀ d : HI.Link L → ℝ, (∀ i, |d i| ≤ (Nn L)^5) →
                    Field D p Q (B f hf) U ev g d (costs D hD hM F.νt (r q.Df q.Λ q.r₀ q.ε₀))
                      (pf (D.τ * (2*L*n)) (two (Hmu D L ε μ)) / Zc b cst hor F { q with ε := ε } L μ m n)

/-! ### for all constants -/
section univ
open FH.R5 (Tl item3)
open FH.RZ (Setup Known RK bs)
omit [FHGR.U.Item3]

/-- the premises of `RZ.NeedH13` before a statement about its constants -/
def ForAll (S : ∀ (_ : FHGR.U.Item3) (D : Local) (_ : D.Good) (_ : CstF), Prop) : Prop :=
  ∃ Cf : ℝ → ℝ, ∀ (T : Tl) (D : Local) (hD : D.Good) (cst : CstF), Setup Cf T D cst → Known T D hD cst →
    @FH.O87.StateRules (item3 T) RK (FH.P.modelP D (R6.prefB D (bs hD) cst)) → S (item3 T) D hD cst

def NeedH9U (hor : Bool) : Prop := ForAll fun I D hD cst => @NeedH9 I D RK (bs hD) cst hor
def NeedExactU (hor : Bool) : Prop := ForAll fun I D hD cst => @NeedExact I D RK (bs hD) cst hor
def NeedFieldU (hor : Bool) : Prop := ForAll fun I D hD cst => @NeedField I D hD RK (bs hD) cst hor
end univ

end FH.C86Q.Final
