/- Work with a genuine normalized failure sequence and a fixed gauge mode. Its probability law is independent of the bookkeeping loss in the witness. -/
import FH.V22_Marked
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}

def allowance (Y : Fixd) := Y.Cadm + 4 + 12

def Tasks (kmax : ℝ) (cs : ℕ → Case) (q : (Fin 3 → ℝ) → ℝ) :=
  ∀ s : ℕ → ℕ, StrictMono s → FH.U.Need_D_17 kmax (cs ∘ s) q ∧
    FH.U.Need_D_19 (cs ∘ s) q ∧ FH.U.Need_D_20 (cs ∘ s)

structure Run (rk : RankRule) (Y : Fixd) (Df0 kmax cq Cq : ℝ)
    (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag)
    (q : (Fin 3 → ℝ) → ℝ) (q₀ : ℝ) (ℓ : ℝ≥0∞) (md : Mode) (gg : ℕ → ℝ) : Prop where
  normal : FH.U.WSqv rk Y Df0 1 (allowance Y) q₀ ℓ md cs ws gg
  positive : 0 < q₀
  nonzero : ℓ ≠ 0
  cases : (∀ n, (cs n).H = ⊤) ∨ ∀ n, (cs n).H ≠ ⊤
  lower : ∀ n, FH.U.LowerCase (cs n) Y.Cadm
  density : QOk q cq Cq
  sharp : GAt Y cs q
  tasks : Tasks kmax cs q
  fails : ∀ n, FH.U.Fails rk Y (cs n) (ws n) (es n)

def Finishes (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag) :=
  ∀ᶠ n in atTop, (ws n).EC rk (cs n) (es n).cnd (bad5 rk (cs n)) ≤ er (1 / 4)

def Normalized (rk : RankRule) (Y : Fixd) (kmax cq Cq : ℝ) : Prop :=
  ∃ Df0, ∀ {cs ws es q q₀ ℓ md gg},
    Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg → Finishes rk cs ws es

theorem sub_tasks (h : Tasks kmax cs q) {s : ℕ → ℕ} (hs : StrictMono s) :
    Tasks kmax (cs ∘ s) q := fun _ ht => h _ (hs.comp ht)

theorem sub_sharp (h : GAt Y cs q) {s : ℕ → ℕ} (hs : StrictMono s) :
    GAt Y (cs ∘ s) q :=
  fun ρ hr z et he => hs.tendsto_atTop.eventually (h ρ hr z et he)

#print axioms sub_tasks
#print axioms sub_sharp
end FH.V22
