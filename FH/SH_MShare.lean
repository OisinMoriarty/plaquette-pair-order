/-
  Retained flags preserve all placement probabilities. Lost flags pay only their exponential premiums.
-/
import FH.SH_MFlag
import FH.U_FMeas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {G : Graph} {lam : Record} {ℓ L : List Ev}

variable {u v : ι → Word} {Fl : List Flag} {Fi : ι → List Flag} {fee : ℝ}

def premium (Fl : List Flag) : ℝ :=
  (Fl.map fun F => F.rho * F.r ^ (3 / 2 : ℝ)).sum

def odds (rk : RankRule) (P : Params) (H : ℝ≥0∞) (Fl : List Flag)
    (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) : ℝ≥0∞ :=
  (Fl.map fun F => chance rk P H F Q lam G ℓ).prod

structure Retain (I : Finset ι) (B : ι → Box) (Fl : List Flag) (Fi : ι → List Flag)
    (fee : ℝ) : Prop where
  large : ∀ i ∈ I, ∀ F ∈ Fi i, 256 ≤ F.r ∧ (B i).deep F.x (16*F.r)
  sub : ∀ p : Flag → ℝ≥0∞, (∀ F, p F ≤ 1) →
    (Fl.map p).prod ≤ ∏ i ∈ I, ((Fi i).map p).prod
  pay : premium Fl ≤ fee + ∑ i ∈ I, premium (Fi i)

theorem odds_eq (rk : RankRule) (P : Params) (H : ℝ≥0∞) (Fl : List Flag)
    (Q : Box) {lam : Record} (hp : plain lam) (G : Graph)
    {n : ℕ} (s : Fin n → ℝ) (e : Fin n → FreeEvent) :
    odds rk P H Fl Q lam G (lst s e) =
    (Fl.map fun F => F.prob rk P H ⟨Q,lam,G,⟨n,s,e⟩,false⟩).prod := by
  simp only [odds,chance_eq rk P H _ Q hp G s e]

theorem Paths.odds_le (p : Paths I B Q lam G L ℓ u v) (hr : Retain I B Fl Fi fee)
    (rk : RankRule) (P : Params) (H : ℝ≥0∞) :
    odds rk P H Fl Q lam G ℓ ≤ ∏ i ∈ I,
      odds rk P H (Fi i) (B i) (recP (B i) lam L (u i) (v i)) G (part (B i) ℓ) := by
  refine (hr.sub (fun F => chance rk P H F Q lam G ℓ) (fun F => chance_le rk P H F Q lam G ℓ)).trans_eq ?_
  refine Finset.prod_congr rfl fun i hi => congrArg List.prod (List.map_congr_left fun F hf => ?_)
  exact (p.chance_eq i hi (hr.large i hi F hf).1 (hr.large i hi F hf).2 rk P H).symm

theorem odds_borel {rk : RankRule} (h : FH.U.MeasOk rk) (P : Params) (H : ℝ≥0∞)
    (Fl : List Flag) (Q : Box) {lam : Record} (hp : plain lam) (G : Graph) :
    Borel (odds rk P H Fl Q lam G) := by
  intro n e
  simp only [odds_eq rk P H Fl Q hp G _ e]
  induction Fl with
  | nil => simp
  | cons F L ih =>
    simp only [List.map_cons,List.prod_cons]
    exact (FH.U.prob_meas h _ _ F _ _ _ n e).mul ih

#print axioms Paths.odds_le
#print axioms odds_borel
end FH.QG.SH.MF
