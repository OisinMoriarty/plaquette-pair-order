/-
C.10 is available on the retained histories, including weak agreement.
Only earlier LCrS on the subtype are used. All stage symbols in the
conclusion are the actual original pot and fam restricted to the subtype.
-/
import FH.Clip_NP_General_Stage
import FH.Clip_NP_General_Cut
import FH.Clip_NP_General_Loc
import FH.Clip_NP_General_Input
import FH.Plus_Data
import FH.Weak_Stage
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.R6.CN
variable {E : M.Ext → Prop} (h : Cover M g S E)
include h

theorem Cover.prior {A Cr : ℝ} (ha : 0 ≤ A) (rd : Ready c C₅ Cr R₀)
    (a : Mod6 M mG Ki ok g agree c C₅ R₀) (b : LocalK M g S agree)
    (ko : OkC ok) {F : Fam M g} (fi : R6.In5 mG agree c (c.lam R₀ 0) Cr F)
    (fl : ∀ i, LokS ok (F.lab i)) (k : ℕ) (hp : ∀ j < k, 200 * c.Rj R₀ j ≤ M.per)
    (prev : ∀ j < k, LCrS (keep M S) ok g (c.Rj R₀ j)
      (pot S (FH.C.stage c R₀ F j).1) c.r₀ c.K c.Ccl c.ccl A) :
    CN.Pre5 (M:=keep M S) mG ok (agrees M S agree) (thin c A) R₀ k
      (pot S (FH.C.stage c R₀ F k).1) (fam S (FH.C.stage c R₀ F k).2) := by
  have t := rd A ha _ _ _ _ _ _ _ (h.mod a b) (okc S ko) (in5 S fi)
    (fun i => lok S (fl i)) k hp (fun j hj => by rw [h.stage]; exact prev j hj)
  rw [h.stage] at t
  exact t
end FH.RiskH.NP.Part

namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part
open FH.CN (spn_lokS)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

def Good (s : Data) (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    LCrS (model s.g d J s.P hor) (Spn (M:=s.M d J hor) (s.initial d J hor)) s.g (s.R k)
      (pot (chosen s.g d J) (s.S d J hor k).1) s.c.r₀ s.c.K s.c.Ccl s.c.ccl (s.A + 1)

def Prior (s : Data) (k d J : ℕ) [NeZero d] [NeZero J] (hor b : Bool) : Prop :=
  CN.Pre5 (M:=model s.g d J s.P hor) (mGB d J) (Spn (M:=s.M d J hor) (s.initial d J hor))
    (agrees (s.M d J hor) (chosen s.g d J) (sees b)) (thin s.c (s.A+1)) s.q.R₀ k
    (pot (chosen s.g d J) (s.S d J hor k).1) (fam (chosen s.g d J) (s.S d J hor k).2)

set_option maxHeartbeats 600000 in
theorem prior (hv : s.Valid) (hp : s.Period k d J) (hor b : Bool)
    (prev : ∀ j < k, Good s j) : Prior s k d J hor b := by
  have bi :
      Mod6 (s.M d J hor) (mGB d J) KiB (Spn (M:=s.M d J hor) (s.initial d J hor)) s.g (sees b) s.c c5 s.q.R₀ ∧
      R6.In5 (M:=s.M d J hor) (mGB d J) (sees b) s.c (s.c.lam s.q.R₀ 0) 14
        (s.initial d J hor) := by
    cases b
    · exact hv.base k d J hor hp
    · exact Weak.start (hv.base k d J hor hp)
  obtain ⟨md,fi⟩ := bi
  exact (cover s.g d J s.P hor).prior hv.hA hv.ready md (localK _ _ hor b)
    (spn_ok _ fun i => (fi.ok i).conn.1) fi (spn_lokS _ fi.flag) k
    (fun j hj => le_min (hp.lower hv hj.le).hd (hp.lower hv hj.le).hJ)
    (fun j hj => prev j hj d J hor (hp.lower hv hj.le))

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.prior
