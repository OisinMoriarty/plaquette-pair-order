/-
H.8(a). Lift all five C.5 families and the actual C.stage indices.
The passive variables, flags, marker sets and measures come from the
existing labels. No extra probed scalar reference model is assumed.
-/
import FH.C86Z_Ratio

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.W13.Slot FH.C

variable {M : PM} {α : Type} {U : Pot M} {F : Fam M 0} {L L' : Label M 0}
  {y : Fld}

/-- Choose a coefficient at the same branch as the C label. -/
def chooseJ (p : Prop) [Decidable p] (K : LabelJ α L) (K' : LabelJ α L') :
    LabelJ α (if p then L else L') := by
  split
  · exact K
  · exact K'

variable [Fintype α]

section definitions
variable (W : InnerJ α M) (P : PotJ α U) (H : FamJ α F) (R : ℝ) (b j : ℕ) (c₀ ε : ℝ)

def particleJ : ∀ p : Particle F b, LabelJ α (p.asLabel U F R b c₀)
  | .inl a => H.lab a
  | .inr a => ⟨fun ω G _ _ => -correctionJ W P (H.lab a.1) R ω G⟩

def clusterJ (c : CIx F R b) : LabelJ α (cluster U F R b c₀ c) :=
  ⟨fun ω G θ s => Jet.base (c.1.1.factorial : ℂ)⁻¹ *
    ∏ i, (particleJ W P H R b c₀ (c.1.2 i)).val ω G (θ i) (fun k => s ⟨i,k⟩)⟩

def failedJ (K : LabelJ α L) : LabelJ α (failed R b L) :=
  ⟨fun ω G θ s => K.val ω G θ.1 θ.2 * Jet.base (M.fail 0 (s ()) ω G : ℂ)⟩

def trueResJ (K : LabelJ α L) : LabelJ α (trueRes U F R b j ε L) :=
  ⟨fun ω G θ s => K.val ω G θ.1 s * ∑ i,
    Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) *
      resJ W P H R b j (θ.2.2 i) ω G⟩

def dumResJ (K : LabelJ α L) : LabelJ α (dumRes U F R b j c₀ ε L) :=
  ⟨fun ω G q _ => excludeJ L R G (-∑ i, trialJ W P K q i ω G * resJ W P H R b j (q.2 i) ω G)⟩

def newFamJ : FamJ α (newFam U F R b j c₀ ε) where
  lab
    | .inl c => clusterJ W P H R b c₀ c
    | .inr (.inl a) => H.lab a.1
    | .inr (.inr (k,a)) => chooseJ (k = 0) (failedJ R b (H.lab a.1))
        (chooseJ (k = 1) (trueResJ W P H R b j ε (H.lab a.1))
          (dumResJ W P H R b j c₀ ε (H.lab a.1)))

def stepJ : StateJ α (U.add (Vpot U F R b j), newFam U F R b j c₀ ε) :=
  ⟨P.add (newPotJ W P H R b j), newFamJ W P H R b j c₀ ε⟩

def stageJ (c : Cst) (R₀ : ℝ) {F₀ : Fam M 0} (H₀ : FamJ α F₀) :
    ∀ k, StateJ α (stage c R₀ F₀ k)
  | 0 => ⟨PotJ.zero M,H₀⟩
  | k+1 =>
    let s := stageJ c R₀ H₀ k
    stepJ W s.pot s.fam (c.Rj R₀ k) (2 ^ k) k c.c₀ (c.eps R₀ k)

end definitions

def StateJ.Proj {s : Pot M × Fam M 0} (D : StateJ α s) (y : Fld) : Prop :=
  D.pot.Proj y ∧ D.fam.Proj y

variable {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {K' : LabelJ α L'}
  {H : FamJ α F}

theorem proj_choose (p : Prop) [d : Decidable p] (ha : K.Proj y) (hb : K'.Proj y) :
    (chooseJ p K K').Proj y := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb

theorem proj_particle (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y)
    (R b c₀) (p : Particle F b) : (particleJ W P H R b c₀ p).Proj y := by
  cases p with
  | inl a => exact hf a
  | inr a =>
    intro ω G θ s
    change Jet.zeroProbe (-correctionJ W P (H.lab a.1) R ω G) = -GA U _ R y ω G
    rw [map_neg, proj_correction hw hu (hf a.1)]

theorem proj_cluster (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y)
    (R b c₀) (c : CIx F R b) : (clusterJ W P H R b c₀ c).Proj y := by
  intro ω G θ s
  change Jet.zeroProbe (Jet.base (c.1.1.factorial : ℂ)⁻¹ *
    ∏ i, (particleJ W P H R b c₀ (c.1.2 i)).val ω G (θ i) (fun k => s ⟨i,k⟩)) = _
  rw [map_mul, Jet.zeroProbe_base, map_prod]
  exact congrArg ((c.1.1.factorial : ℂ)⁻¹ * ·) (Finset.prod_congr rfl
    fun i _ => proj_particle hw hu hf R b c₀ (c.1.2 i) ω G (θ i) (fun k => s ⟨i,k⟩))

theorem proj_failed (hk : K.Proj y) (R b) : (failedJ R b K).Proj y := by
  intro ω G θ s
  change Jet.zeroProbe (K.val ω G θ.1 θ.2 * Jet.base (M.fail 0 (s ()) ω G : ℂ)) = _
  rw [map_mul, hk, Jet.zeroProbe_base]
  rfl

theorem proj_trueRes (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y) (hk : K.Proj y)
    (R b j ε) : (trueResJ W P H R b j ε K).Proj y := by
  intro ω G θ s
  change Jet.zeroProbe (K.val ω G θ.1 s * ∑ i,
    Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) *
      resJ W P H R b j (θ.2.2 i) ω G) = _
  simp only [map_mul, hk _ _ _ _, map_sum, Jet.zeroProbe_base, proj_res hw hu hf]
  rfl

theorem proj_dumRes (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y) (hk : K.Proj y)
    (R b j c₀ ε) : (dumResJ W P H R b j c₀ ε K).Proj y := by
  intro ω G q s
  change Jet.zeroProbe (excludeJ L R G
    (-∑ i, trialJ W P K q i ω G * resJ W P H R b j (q.2 i) ω G)) = _
  rw [proj_exclude L R ω]
  simp only [map_neg, map_sum, map_mul, proj_trial hw hu hk, proj_res hw hu hf]
  rfl

theorem proj_newFam (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y)
    (R b j c₀ ε) : (newFamJ W P H R b j c₀ ε).Proj y := by
  rintro (c | a | ⟨k,a⟩)
  · exact proj_cluster hw hu hf R b c₀ c
  · exact hf a.1
  · exact proj_choose (k = 0) (proj_failed (hf a.1) R b)
      (proj_choose (k = 1) (proj_trueRes hw hu hf (hf a.1) R b j ε)
        (proj_dumRes hw hu hf (hf a.1) R b j c₀ ε))

theorem proj_step (hw : W.Proj y) (hu : P.Proj y) (hf : H.Proj y)
    (R b j c₀ ε) : (stepJ W P H R b j c₀ ε).Proj y := by
  refine ⟨?_, proj_newFam hw hu hf R b j c₀ ε⟩
  rintro (a | a) ω G
  · exact hu a ω G
  · exact proj_newPot hw hu hf R b j a ω G

/-- Projection of the entire lifted stage, for every prefix length. -/
theorem proj_stage (hw : W.Proj y) (hf : H.Proj y) (c : Cst) (R₀ : ℝ) (k : ℕ) :
    (stageJ W c R₀ H k).Proj y := by
  induction k with
  | zero =>
    refine ⟨?_,hf⟩
    intro a
    exact Empty.elim a
  | succ k ih =>
    rw [stageJ]
    exact proj_step hw ih.1 ih.2 _ _ _ _ _

#print axioms proj_choose
#print axioms proj_particle
#print axioms proj_cluster
#print axioms proj_failed
#print axioms proj_trueRes
#print axioms proj_dumRes
#print axioms proj_newFam
#print axioms proj_step
#print axioms proj_stage
end FH.C86Z
