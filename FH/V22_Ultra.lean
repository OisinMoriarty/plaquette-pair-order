/- All fixed-alphabet tests pass simultaneously along one system of histories. -/
import FH.V22_Screen
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}
variable {U : Ultrafilter Trial} {R₀ R₁ : Trial → Prop}


def Often (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag) (j : ℕ) :=
  ∀ n, er (1/8) < (ws n).EC rk (cs n) (es n).cnd (front rk (cs n) j)

def Keeps (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (R : Trial → Prop) :=
  ∀ᶠ n in atTop, ∀ h : Sample rk (cs n) (ws n),
    Risk h.mean (fun fl => R (n,fl)) (1/32)

structure Selected (rk : RankRule) (cs : ℕ → Case) (ws : ℕ → Wit) (es : ℕ → Flag) (j : ℕ)
    (U : Ultrafilter Trial) : Prop where
  accepts : (U : Filter Trial) ≤ certain rk cs ws
  support : ∀ᶠ v in (U : Filter Trial), ∃ h : Sample rk (cs v.1) (ws v.1), h.mean.live v.2
  front : ∀ᶠ v in (U : Filter Trial), er (1/16) < high rk (cs v.1) (ws v.1) (es v.1) j v.2

theorem Run.select (a : Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (hy : FixOk Y) (hm : FH.U.MeasOk rk) (hd : 26 ≤ Df0) (v : Regular cs)
    (u : Often rk cs ws es j) (b : Keeps rk cs ws R₀) :
    ∃ U, Selected rk cs ws es j U ∧ ∀ᶠ p in (U : Filter Trial), R₀ p := by
  let H : Set Trial := {p | (∃ h : Sample rk (cs p.1) (ws p.1), h.mean.live p.2) ∧
    er (1/16) < high rk (cs p.1) (ws p.1) (es p.1) j p.2 ∧ R₀ p}
  have nb : NeBot (certain rk cs ws ⊓ 𝓟 H) := by
    refine inf_principal_neBot_iff.mpr ?_
    intro A hA
    obtain ⟨n,⟨h,t⟩,r⟩ := (((a.samples hy hm hd).and b).and
      ((show ∀ ε > 0, ∀ᶠ n in atTop, ∀ h : Sample rk (cs n) (ws n),
        Risk h.mean (fun fl => (n,fl) ∈ A) ε from hA) (1/32) (by norm_num))).exists
    obtain ⟨fl,l,⟨m,s⟩,p⟩ := one_pick h (a.fails n).extra (by linarith [v.large n]) (u n) (r h) (t h)
    exact ⟨(n,fl),m,⟨h,l⟩,p,s⟩
  obtain ⟨U,g⟩ := Ultrafilter.exists_le (certain rk cs ws ⊓ 𝓟 H)
  have z : ∀ᶠ p in (U : Filter Trial), p ∈ H := le_principal_iff.mp (le_inf_iff.mp g).2
  exact ⟨U,⟨(le_inf_iff.mp g).1,z.mono (fun _ h => h.1),z.mono (fun _ h => h.2.1)⟩,
    z.mono (fun _ h => h.2.2)⟩

#print axioms Run.select
end FH.V22
