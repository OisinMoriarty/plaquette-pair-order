/-
An exact comparison at every stage. Neither a reindexing nor a change of
the coefficients is required. A raw predicate parameter lets us rewrite
the cluster subtype before comparing the families.
-/
import FH.IX_Particle
import FH.IX_Flags
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Audit
open Classical
variable {M : PM} {g : ℝ} {L K : Label M g} {U : Pot M} {F H : Fam M g}
variable {R : ℝ} {j W : ℕ} {c₀ δ : ℝ}


def fresh (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ δ : ℝ)
    (T : Raw F W → Prop) : Fam M g where
  ι := {a : Raw F W // T a} ⊕ {a : F.ι // ¬ Elig W (F.lab a)} ⊕
    (Fin 3 × {a : F.ι // Elig W (F.lab a)})
  lab
    | .inl c => group U F R W c₀ c.1
    | .inr (.inl a) => F.lab a.1
    | .inr (.inr (k, a)) => if k = 0 then failed R W (F.lab a.1)
        else if k = 1 then trueRes U F R W j δ (F.lab a.1)
        else dumRes U F R W j c₀ δ (F.lab a.1)

theorem present (U : Pot M) (F : Fam M g) (R : ℝ) (W j : ℕ) (c₀ δ : ℝ) :
    newFam U F R W j c₀ δ = fresh U F R W j c₀ δ (passing F R W) := by
  unfold newFam fresh
  congr 1
  funext p
  rcases p with c|a|⟨k,a⟩ <;> rfl

theorem next (h : SameFam F H) (ht : Holds M g R) (U : Pot M) (W j : ℕ) (c₀ δ : ℝ) :
    SameFam (newFam U F R W j c₀ δ) (newFam U H R W j c₀ δ) := by
  obtain ⟨m,hl,hm,hp,rfl⟩ := h
  have hf : SameFam F (patch F m) := ⟨m,hl,hm,hp,rfl⟩
  have ha (a : F.ι) : SameLab (F.lab a) ((patch F m).lab a) := ⟨hl a,_,hm a,hp a,rfl⟩
  rw [present,present,admission]
  unfold fresh
  apply tag
  rintro (c|a|⟨k,a⟩)
  · exact clustered ha U R W c₀ _
  · exact ha _
  · dsimp only
    split_ifs
    · exact (ha _).hold ht W
    · exact (ha _).real hf ht U W j δ
    · exact (ha _).dum hf ht U W j c₀ δ

theorem stages (h : SameFam F H) (c : Cst) (R₀ : ℝ) (j : ℕ)
    (ht : ∀ i < j, Holds M g (c.Rj R₀ i)) :
    (stage c R₀ F j).1 = (stage c R₀ H j).1 ∧
      SameFam (stage c R₀ F j).2 (stage c R₀ H j).2 := by
  induction j with
  | zero => exact ⟨rfl,h⟩
  | succ j ih =>
    obtain ⟨hu,hf⟩ := ih fun i hi => ht i (by omega)
    dsimp only [stage]
    rw [hu,step hf]
    exact ⟨rfl,next hf (ht j (Nat.lt_succ_self j)) _ _ _ _ _⟩
end FH.RiskH.Audit
#print axioms FH.RiskH.Audit.stages
