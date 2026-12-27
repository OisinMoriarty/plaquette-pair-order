/-
A deterministic change of chart. Neither the integer shift nor the adjusted
convention is allowed to depend on the trial's side length or displacement.
-/
import FH.Trials_Region
import FH.Trials_Tests
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

def stride (p : ℕ) (x : ℝ) : ℤ := (p:ℤ) * round (x/p)
def offs (Q : Box) (d : ℕ) (a : V3) : Site :=
  (stride d (a.1 - (mid Q).1),stride d (a.2.1 - (mid Q).2.1))
def offt (Q : Box) (J : ℕ) (a : V3) : ℤ := stride J (a.2.2 - (mid Q).2.2)

def localPhase (Q : Box) (d : ℕ) (a : V3) (v : Cv8) := adjust (offs Q d a) (phs v)

theorem chart (Q : Box) (d J : ℕ) (a : V3) :
    center Q d J a + point (offs Q d a) (offt Q J a) = a := by
  ext <;> simp only [center,point,offs,offt,stride,rlc,mid,Prod.fst_add,Prod.snd_add,cdf]
  all_goals push_cast; ring

theorem trial (Q : Box) (d J : ℕ) (a : V3) (v : Cv8) (u : ℝ) (c : V3) :
    shift (offs Q d a) (offt Q J a)
      (FHG.cand (localPhase Q d a v) (center Q d J a) u c) = FHG.cand (phs v) a u c := by
  rw [localPhase,candidate,chart]

structure Periodic (d J : ℕ) [NeZero d] (z : Site) (j : ℤ) : Prop where
  spatial : ∀ x, tp d (x + z) = tp d x
  time : ∃ k : ℤ, j = (J:ℤ)*k

omit [NeZero J] in
theorem chart_per (Q : Box) (a : V3) : Periodic d J (offs Q d a) (offt Q J a) := by
  constructor
  · intro x
    exact tp_eq.mpr ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩
  · exact ⟨_,rfl⟩

theorem Periodic.reduce (h : Periodic d J z j) (t : ℝ) : md J (t+j) = md J t := by
  obtain ⟨k,rfl⟩ := h.time
  obtain ⟨i,hi⟩ := md_ex (J:=J) (t + (↑((J:ℤ)*k):ℝ))
  obtain ⟨l,hl⟩ := md_ex (J:=J) t
  have h₁ := md_pos (J:=J) (t + (↑((J:ℤ)*k):ℝ))
  have h₂ := md_pos (J:=J) t
  refine period_unique (J:=J) (i:=k+i) ?_ hl ?_ ?_
  · rw [hi]; push_cast; ring
  all_goals linarith [h₁.1,h₁.2,h₂.1,h₂.2]

theorem t1_add (Q : Box) (z : Site) (j : ℤ) : (shift z j Q).t1 = Q.t1 + j := by
  change Q.t0 + j + Q.len = Q.t0 + Q.len + j
  ring

theorem Periodic.arc (h : Periodic d J z j) (Q : Box) (t : ℝ) :
    inT (shift z j Q) J t ↔ inT Q J t := by
  obtain ⟨k,rfl⟩ := h.time
  rw [inT_ex,inT_ex,t1_add]
  simp only [Translate.shift]
  constructor
  · rintro ⟨i,hi,hl⟩
    refine ⟨i-k,?_⟩
    push_cast at *
    constructor <;> linarith
  · rintro ⟨i,hi,hl⟩
    refine ⟨i+k,?_⟩
    push_cast at *
    constructor <;> linarith
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.trial
#print axioms FH.RiskH.Tests.Periodic.arc

