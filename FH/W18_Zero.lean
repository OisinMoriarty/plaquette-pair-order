/-
FH.W18_Zero. The stages at field 0. `fz` freezes the field at 0: every coefficient and density is replaced by its value at 0.
`fz_stage`: the stages of the frozen family are the frozen stages (each formula of a stage is taken at one field only). So two models
with other densities w, wi, wo and other start coefficients, equal at field 0, have the same stages at 0, and `LCrS`, which reads
field 0 only, is the same for both (`lc_same`). No smallness, no induction C.13.
-/
import FH.W14_Asm
import FH.IX_Stage
open MeasureTheory FH.C
set_option linter.all false
noncomputable section
namespace FH.W18.Zero
open FH Classical FH.W14.Twist
open FH.RiskH.Audit (Raw group passing present fresh)
open FH.R6.CN (LCrS)

variable {M : PM} {w : Fld → M.Hist → ℂ} {wi wo : M.Cb → Fld → M.Hist → ℂ}

/-- the density at field 0 -/
abbrev w0 (M : PM) : M.Cb → Fld → M.Hist → ℂ := fun Q _ ω => M.wi Q 0 ω
def fL (w wo) (L : Label M 0) : Label (tw M w (w0 M) wo) 0 := tL w (w0 M) wo L fun ω G θ s _ => L.f ω G θ s 0
def fF (w wo) (F : Fam M 0) : Fam (tw M w (w0 M) wo) 0 := ⟨F.ι,fun a => fL w wo (F.lab a)⟩
def fP (w wo) (U : Pot M) : Pot (tw M w (w0 M) wo) := ⟨U.ι,U.sup,fun a ω G _ => U.val a ω G 0,U.gen⟩

variable (U : Pot M) (F : Fam M 0) (L : Label M 0) (R : ℝ) (W j : ℕ) (c₀ δ : ℝ)

theorem fV : Vpot (fP w wo U) (fF w wo F) R W j = fP w wo (Vpot U F R W j) := rfl

theorem fpass : passing (fF w wo F) R W = passing F R W := by
  have hs (p : Particle F W) : (Particle.lab (F := fF w wo F) (W := W) p).S = p.lab.S := by cases p <;> rfl
  have ht (p : Particle F W) : tS R W (Particle.lab (F := fF w wo F) (W := W) p) = tS R W p.lab := by cases p <;> rfl
  have hu (p : Particle F W) : Particle.tru (F := fF w wo F) (W := W) p = p.tru := by cases p <;> rfl
  funext c
  dsimp only [passing]
  simp only [hs,ht,hu]

theorem fpart (p : Particle F W) : Particle.asLabel (fP w wo U) (fF w wo F) R W c₀ p = fL w wo (p.asLabel U F R W c₀) := by
  rcases p with a|a <;> rfl

theorem fgroup (p : Raw F W) : group (fP w wo U) (fF w wo F) R W c₀ p = fL w wo (group U F R W c₀ p) := by
  have ht (a : Particle F W) : tS R W (Particle.lab (F := fF w wo F) (W := W) a) = tS R W a.lab := by cases a <;> rfl
  unfold group
  simp only [ht,fpart]
  rfl

theorem fnext : newFam (fP w wo U) (fF w wo F) R W j c₀ δ = fF w wo (newFam U F R W j c₀ δ) := by
  rw [present,present,fpass]
  unfold fresh fF
  congr 1
  funext z
  rcases z with p|a|⟨k,a⟩
  · exact fgroup U F R W c₀ p.1
  · rfl
  · dsimp only
    split_ifs <;> rfl

/-- **all stages** -/
theorem fz_stage (c : Cst) (R₀ : ℝ) (k : ℕ) : stage c R₀ (fF w wo F) k = (fP w wo (stage c R₀ F k).1,fF w wo (stage c R₀ F k).2) := by
  induction k with
  | zero =>
    dsimp only [C.stage,Pot.zero,fP]
    congr 2
    all_goals funext a; exact a.elim
  | succ k ih =>
    dsimp only [C.stage]
    rw [ih]
    dsimp only
    rw [fV,fnext]
    congr 1
    unfold Pot.add fP
    congr 1
    funext a
    cases a <;> rfl

/-- `LCrS` reads field 0 only -/
theorem lc_fz {ok : Finset M.Cell → ML M → Prop} {R' r₀ K Ccl ccl Clow : ℝ} :
    LCrS (tw M w (w0 M) wo) ok 0 R' (fP w wo U) r₀ K Ccl ccl Clow ↔ LCrS M ok 0 R' U r₀ K Ccl ccl Clow :=
  ⟨fun h => ⟨h.C12,h.C13⟩,fun h => ⟨h.C12,h.C13⟩⟩

/-- **two models equal at field 0** -/
theorem lc_same {φ : ∀ a, Fn (F.lab a)} (h : ∀ Q ω, wi Q 0 ω = M.wi Q 0 ω) (hf : ∀ a ω G θ s, φ a ω G θ s 0 = (F.lab a).f ω G θ s 0)
    (c : Cst) (R₀ : ℝ) (k : ℕ) {ok : Finset M.Cell → ML M → Prop} {R' r₀ K Ccl ccl Clow : ℝ} :
    LCrS (tw M w wi wo) ok 0 R' (stage c R₀ (tF w wi wo F φ) k).1 r₀ K Ccl ccl Clow ↔ LCrS M ok 0 R' (stage c R₀ F k).1 r₀ K Ccl ccl Clow := by
  have e : (w0 (tw M w wi wo) : M.Cb → Fld → M.Hist → ℂ) = w0 M := by funext Q y ω; exact h Q ω
  rw [← lc_fz (w := w) (wo := wo) (stage c R₀ F k).1, ← lc_fz (M := tw M w wi wo) (w := w) (wo := wo) (stage c R₀ (tF w wi wo F φ) k).1]
  have a := congrArg Prod.fst (fz_stage (w := w) (wo := wo) F c R₀ k)
  have b := congrArg Prod.fst (fz_stage (M := tw M w wi wo) (w := w) (wo := wo) (tF w wi wo F φ) c R₀ k)
  dsimp only at a b
  rw [← a, ← b]
  have key : ∀ v : M.Cb → Fld → M.Hist → ℂ, v = w0 M →
      (LCrS (tw M w v wo) ok 0 R' (stage c R₀ (tF w v wo F fun a ω G θ s _ => φ a ω G θ s 0) k).1 r₀ K Ccl ccl Clow ↔
        LCrS (tw M w (w0 M) wo) ok 0 R' (stage c R₀ (fF w wo F) k).1 r₀ K Ccl ccl Clow) := by
    rintro _ rfl
    have : (fun a ω G θ s (_ : Fld) => φ a ω G θ s 0 : ∀ a, Fn (F.lab a)) = fun a ω G θ s _ => (F.lab a).f ω G θ s 0 := by
      funext a ω G θ s _; exact hf a ω G θ s
    rw [this]; rfl
  exact key _ e

#print axioms fz_stage
#print axioms lc_same
end FH.W18.Zero
