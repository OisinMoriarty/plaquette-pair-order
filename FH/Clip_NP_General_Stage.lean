/-
Stage-by-stage identity under removal of the exceptional histories.
The index sets, marks, flags and weights of all clusters are preserved.
-/
import FH.Clip_NP_General_Term
import FH.IX_Stage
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

open Classical
variable {E : M.Ext → Prop} (h : Cover M g S E) (U : Pot M) (F : Fam M g)
    (R : ℝ) (W j : ℕ) (c₀ δ : ℝ)
include h

open FH
open Audit (passing Raw group present fresh)

omit h in
theorem admission (S : Set M.Hist) :
    passing (fam S F) R W = passing F R W := by
  have hs (p : Particle F W) :
      (Particle.lab (F:=fam S F) (W:=W) p).S = p.lab.S := by cases p <;> rfl
  have ht (p : Particle F W) :
      tS R W (Particle.lab (F:=fam S F) (W:=W) p) = tS R W p.lab := by cases p <;> rfl
  have hu (p : Particle F W) :
      Particle.tru (F:=fam S F) (W:=W) p = p.tru := by cases p <;> rfl
  funext c
  dsimp only [passing]
  simp only [hs,ht,hu]


theorem Cover.particle (p : Particle F W) :
    Particle.asLabel (pot S U) (fam S F) R W c₀ p = lab S (p.asLabel U F R W c₀) := by
  rcases p with a|a
  · rfl
  unfold Particle.asLabel
  dsimp only [lab,fam]
  congr 1
  funext ω G _ _ y
  exact congrArg Neg.neg (h.term U R (F.lab a.1) ω G y)

theorem Cover.cluster (p : Raw F W) :
    group (pot S U) (fam S F) R W c₀ p = lab S (group U F R W c₀ p) := by
  have ht (a : Particle F W) :
      tS R W (Particle.lab (F:=fam S F) (W:=W) a) = tS R W a.lab := by cases a <;> rfl
  unfold group
  simp only [ht,h.particle]
  rfl

theorem Cover.trueRes (L : Label M g) :
    C.trueRes (pot S U) (fam S F) R W j δ (lab S L) = lab S (C.trueRes U F R W j δ L) := by
  unfold C.trueRes resF
  rw [h.V]
  rfl

theorem Cover.dumRes (L : Label M g) :
    C.dumRes (pot S U) (fam S F) R W j c₀ δ (lab S L) =
      lab S (C.dumRes U F R W j c₀ δ L) := by
  unfold C.dumRes lab
  congr 1
  funext ω G θ s y
  apply congrArg (excl L R ω.1 G)
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg₂ (· * ·) (h.ratio U L y _ i _ _) (h.res U F R W j _ _ _ _)

theorem Cover.next :
    newFam (pot S U) (fam S F) R W j c₀ δ = fam S (newFam U F R W j c₀ δ) := by
  rw [present,present,admission]
  unfold fresh fam
  congr 1
  funext z
  rcases z with p|a|⟨k,a⟩
  · exact h.cluster U F R W c₀ p.1
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · exact h.trueRes U F R W j δ _
    · exact h.dumRes U F R W j c₀ δ _

theorem Cover.stage (c : Cst) (R₀ : ℝ) (j : ℕ) :
    C.stage c R₀ (fam S F) j =
      (pot S (C.stage c R₀ F j).1,fam S (C.stage c R₀ F j).2) := by
  induction j with
  | zero =>
    dsimp only [C.stage,Pot.zero,pot]
    congr 2
    all_goals funext a; exact a.elim
  | succ j ih =>
    dsimp only [C.stage]
    rw [ih]
    dsimp only
    rw [h.V,h.next]
    congr 1
    unfold Pot.add pot
    congr 1
    funext a
    cases a <;> rfl

end FH.RiskH.NP.Part
#print axioms FH.RiskH.NP.Part.Cover.stage
