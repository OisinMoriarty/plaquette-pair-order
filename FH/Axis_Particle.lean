/-
True and dummy particles share the embedding of the underlying labels.
The ordered-list connectivity test depends only on support and size.
-/
import FH.Axis_Block
open MeasureTheory FH.C
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Axis
open Classical
variable {M : PM} {g R : ℝ} {W j : ℕ}

variable {L : Label M g} {K : Label (zero M) g}
variable {F : Fam M g} {H : Fam (zero M) g}
variable {U : Pot M} {V : Pot (zero M)}

namespace Family
variable (f : Family F H)

def particle (W : ℕ) : Particle F W ↪ Particle H W :=
  Function.Embedding.sumMap f.e (f.small W)

theorem basic (p : Particle F W) :
    Match p.lab (f.particle W p).lab ∧ (f.particle W p).tru = p.tru := by
  rcases p with i|i
  · exact ⟨f.pair i,rfl⟩
  · exact ⟨f.pair i.1,rfl⟩

theorem item (m : Mass F) (hw : White M) (u : Energy U V) (R : ℝ)
    (c₀ : ℝ) (p : Particle F W) :
    Match (p.asLabel U F R W c₀) ((f.particle W p).asLabel V H R W c₀) := by
  rcases p with i|i
  · exact f.pair i
  · have h := f.pair i.1
    change Match (Particle.asLabel U F R W c₀ (.inr i))
      (Particle.asLabel V H R W c₀ (.inr (f.small W i)))
    refine ⟨Set.univ,1,dA R c₀ (H.lab (f.e i.1)),MeasurableSet.univ,one_pos,
      fun θ ht => (ht (Set.mem_univ θ)).elim,?_⟩
    dsimp only [Particle.asLabel,crop]
    rw [ENNReal.ofReal_one,Measure.restrict_univ,one_smul,h.shape.2.2,h.shape.2.1]
    congr 1
    funext ω G θ s y
    dsimp only
    rw [Complex.ofReal_one,div_one,h.term (m _) hw u R y ω G]
    rfl

theorem vacant (p : Particle H W) (ho : p ∉ Set.range (f.particle W))
    (V : Pot (zero M)) (R c₀ : ℝ) : Silent (p.asLabel V H R W c₀) := by
  rcases p with i|i
  · apply f.tail i
    rintro ⟨k,rfl⟩
    exact ho ⟨.inl k,rfl⟩
  · have hn : i ∉ Set.range (f.small W) := by
      rintro ⟨k,rfl⟩
      exact ho ⟨.inr k,rfl⟩
    have h := f.tail i.1 (sub_off f.e (fun k => (f.pair k).elig W) hn)
    exact ae_of_all _ fun θ ω G s y => by simp [Particle.asLabel,h.term]

def lists (W : ℕ) :
    (Σ n : ℕ, Fin n → Particle F W) ↪ (Σ n : ℕ, Fin n → Particle H W) where
  toFun p := ⟨p.1,fun i => f.particle W (p.2 i)⟩
  inj' := by
    rintro ⟨n,a⟩ ⟨k,b⟩ he
    obtain ⟨hn,hab⟩ := Sigma.mk.inj_iff.mp he
    change n = k at hn
    subst k
    have eq : a = b := funext fun i => (f.particle W).injective (congrFun (eq_of_heq hab) i)
    subst b
    rfl

def accepts (F : Fam M g) (R : ℝ) (W : ℕ) (p : Σ n : ℕ, Fin n → Particle F W) : Prop :=
  2 ≤ p.1 ∧ (∀ i j, Relation.ReflTransGen
    (fun a b => ¬ Disjoint (tS R W (p.2 a).lab) (tS R W (p.2 b).lab)) i j) ∧
  ∀ i j, i ≠ j → (p.2 i).tru = true → (p.2 j).tru = true →
    Disjoint (p.2 i).lab.S (p.2 j).lab.S

theorem accepts_iff (R : ℝ) (W : ℕ) (p : Σ n : ℕ, Fin n → Particle F W) :
    accepts F R W p ↔ accepts H R W (f.lists W p) := by
  have ht (a : Particle F W) := ((f.basic a).1.tS R W).symm
  have hs (a : Particle F W) := (f.basic a).1.shape.1.symm
  have hv (a : Particle F W) := (f.basic a).2
  dsimp only [accepts,lists,Function.Embedding.coeFn_mk]
  simp only [ht,hs,hv]

def clusters (R : ℝ) (W : ℕ) : CIx F R W ↪ CIx H R W :=
  sub (f.lists W) (p:=accepts F R W) (q:=accepts H R W) (f.accepts_iff R W)

end Family
end FH.RiskH.Axis
#print axioms FH.RiskH.Axis.Family.item
#print axioms FH.RiskH.Axis.Family.clusters
