/-
FH.W13L_Pull. Restriction of a jet along an injective map of the coordinates is a ring homomorphism and commutes with integrals,
sums, exponentials and quotients; hence with all stages of the jet recursion. This gives the jets of ONE readout from the joint
jets of a finite family of readouts, exactly.
-/
import FH.C86Z_Stages
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13
open Classical FH.W13.Slot
open FH.C86Z (IntJ intJ sumJ)

variable {α β : Type} [Fintype α] [Fintype β] (φ : β → α)

def pushS (v : Slot β) : Slot α := fun i => (v i).map φ
def Jet.pull0 (A : Jet α) : Jet β := fun v => A (pushS φ v)

theorem pushS_vac : pushS φ (vacant : Slot β) = vacant := rfl
theorem pushS_merge (a b : Slot β) : pushS φ (Slot.merge a b) = Slot.merge (pushS φ a) (pushS φ b) := by
  funext i
  show Option.map φ (a i <|> b i) = (Option.map φ (a i) <|> Option.map φ (b i))
  rcases a i with _ | x <;> rfl
theorem pushS_sep (a b : Slot β) : Slot.sep (pushS φ a) (pushS φ b) ↔ Slot.sep a b := by
  unfold Slot.sep pushS; simp
variable {φ}
theorem pushS_inj (h : Function.Injective φ) : Function.Injective (pushS φ) :=
  fun v w e => funext fun i => Option.map_injective h (congrFun e i)
/-- both factors of a restricted slot are restricted -/
theorem pushS_split {a b : Slot α} {w : Slot β} (hs : Slot.sep a b) (hm : Slot.merge a b = pushS φ w) :
    (∃ a', pushS φ a' = a) ∧ ∃ b', pushS φ b' = b := by
  constructor
  · refine ⟨fun i => if a i = none then none else w i, funext fun i => ?_⟩
    have := congrFun hm i
    unfold Slot.merge pushS at this
    show Option.map φ (if a i = none then none else w i) = a i
    rcases ha : a i with _ | x
    · rw [if_pos rfl]; rfl
    · simpa [ha] using this.symm
  · refine ⟨fun i => if b i = none then none else w i, funext fun i => ?_⟩
    have := congrFun hm i
    unfold Slot.merge pushS at this
    show Option.map φ (if b i = none then none else w i) = b i
    rcases hb : b i with _ | x
    · rw [if_pos rfl]; rfl
    · have ha : a i = none := (hs i).resolve_right (by rw [hb]; simp)
      simpa [ha, hb] using this.symm

theorem pull0_mul (h : Function.Injective φ) (A B : Jet α) : Jet.pull0 φ (A*B) = Jet.pull0 φ A * Jet.pull0 φ B := by
  funext w
  show (A*B) (pushS φ w) = (Jet.pull0 φ A * Jet.pull0 φ B) w
  rw [Jet.prod_cf, Jet.prod_cf, ← Finset.sum_product', ← Finset.sum_product']
  symm
  refine Finset.sum_of_injOn (fun p : Slot β × Slot β => (pushS φ p.1,pushS φ p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ _ ⟨c,e⟩ _ q
    exact Prod.ext (pushS_inj h (Prod.ext_iff.1 q).1) (pushS_inj h (Prod.ext_iff.1 q).2)
  · intro p _; exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
  · rintro ⟨a,b⟩ _ hn
    refine if_neg fun q => hn ?_
    obtain ⟨⟨a',ha⟩,b',hb⟩ := pushS_split q.1 q.2
    exact ⟨(a',b'),Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,Finset.mem_univ _⟩),Prod.ext ha hb⟩
  · rintro ⟨a,b⟩ _
    have e : (Slot.sep (pushS φ a) (pushS φ b) ∧ Slot.merge (pushS φ a) (pushS φ b) = pushS φ w) ↔ (Slot.sep a b ∧ Slot.merge a b = w) := by
      rw [pushS_sep, ← pushS_merge]; exact and_congr_right fun _ => (pushS_inj h).eq_iff
    dsimp only
    simp only [e]
    rfl

theorem pull0_base (z : ℂ) : Jet.pull0 φ (Jet.base z : Jet α) = Jet.base z := by
  funext v
  show (Jet.base z : Jet α) (pushS φ v) = (Jet.base z : Jet β) v
  rw [Jet.base_cf, Jet.base_cf]
  have : pushS φ v = vacant ↔ v = vacant := by
    constructor
    · intro h; funext i
      have := congrFun h i
      unfold pushS at this
      simpa [vacant] using this
    · rintro rfl; rfl
  simp only [this]

/-- the homomorphism -/
def Jet.pull (h : Function.Injective φ) : Jet α →+* Jet β where
  toFun := Jet.pull0 φ
  map_one' := pull0_base 1
  map_mul' := pull0_mul h
  map_zero' := rfl
  map_add' _ _ := rfl

variable (h : Function.Injective φ)
theorem pull_base (z : ℂ) : Jet.pull h (Jet.base z) = Jet.base z := pull0_base z
theorem pull_zp (A : Jet α) : Jet.zeroProbe (Jet.pull h A) = Jet.zeroProbe A := rfl
theorem pull_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (F : Ω → Jet α) :
    Jet.pull h (intJ μ F) = intJ μ fun ω => Jet.pull h (F ω) := rfl
theorem pull_tsum {ι : Type*} (F : ι → Jet α) : Jet.pull h (sumJ F) = sumJ fun i => Jet.pull h (F i) := rfl
theorem pull_tail (A : Jet α) : Jet.pull h (FH.C86Z.tailJ A) = FH.C86Z.tailJ (Jet.pull h A) := by
  unfold FH.C86Z.tailJ; rw [map_sub, pull_base, pull_zp]
theorem pull_exp (A : Jet α) : Jet.pull h (FH.C86Z.expJ A) = FH.C86Z.expJ (Jet.pull h A) := by
  unfold FH.C86Z.expJ FH.C86Z.e4
  simp only [map_mul, map_sum, map_pow, pull_base, pull_tail, pull_zp]
theorem pull_defect (A : Jet α) : Jet.pull h (FH.C86Z.defect A) = FH.C86Z.defect (Jet.pull h A) := by
  unfold FH.C86Z.defect
  simp only [map_mul, map_sub, map_one, pull_base, pull_zp, pull_tail, map_neg]
theorem pull_inv (A : Jet α) : Jet.pull h (FH.C86Z.invJ A) = FH.C86Z.invJ (Jet.pull h A) := by
  unfold FH.C86Z.invJ
  simp only [map_mul, map_sum, map_pow, pull_base, pull_defect, pull_zp]
theorem pull_ratio (p : Prop) [Decidable p] (A B : Jet α) :
    Jet.pull h (FH.C86Z.ratioJ p A B) = FH.C86Z.ratioJ p (Jet.pull h A) (Jet.pull h B) := by
  unfold FH.C86Z.ratioJ
  split_ifs <;> simp only [map_mul, map_zero, pull_inv]

theorem pull_linear (f : α → ℂ) : Jet.pull h (FH.C86Z.linear f) = FH.C86Z.linear (f ∘ φ) := by
  funext v
  show FH.C86Z.linear f (pushS φ v) = FH.C86Z.linear (f ∘ φ) v
  unfold FH.C86Z.linear
  have ex : ∀ {γ : Type} [Fintype γ] (F : Fin 4 → γ → Jet γ) (u : Slot γ), (∑ i, ∑ a, F i a : Jet γ) u = ∑ i, ∑ a, F i a u := by
    intro γ _ F u
    exact (Finset.sum_apply u _ _).trans (Finset.sum_congr rfl fun i _ => Finset.sum_apply u _ _)
  rw [ex, ex]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold FH.C86Z.atom
  have key : ∀ a, Function.update (vacant : Slot α) i (some a) = pushS φ v ↔ ∃ b, φ b = a ∧ Function.update (vacant : Slot β) i (some b) = v := by
    intro a
    constructor
    · intro e
      have e1 := congrFun e i
      rw [Function.update_self] at e1
      unfold pushS at e1
      obtain ⟨b,hb,hf⟩ := Option.map_eq_some_iff.1 e1.symm
      refine ⟨b,hf,funext fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, hb]
      · rw [Function.update_of_ne hj]
        have e2 := congrFun e j
        rw [Function.update_of_ne hj] at e2
        unfold pushS at e2
        exact (Option.map_eq_none_iff.1 e2.symm).symm
    · rintro ⟨b,rfl,rfl⟩
      funext j
      unfold pushS
      by_cases hj : j = i
      · subst hj; simp
      · simp [Function.update_of_ne hj, vacant]
  symm
  refine Finset.sum_of_injOn φ (h.injOn) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_ ?_
  · intro a _ hn
    refine if_neg fun e => hn ?_
    obtain ⟨b,hb,_⟩ := (key a).1 e
    exact ⟨b,Finset.mem_coe.2 (Finset.mem_univ _),hb⟩
  · intro b _
    have : (Function.update (vacant : Slot α) i (some (φ b)) = pushS φ v) ↔ Function.update (vacant : Slot β) i (some b) = v := by
      rw [key]
      exact ⟨fun ⟨b',hb,e⟩ => h hb ▸ e,fun e => ⟨b,rfl,e⟩⟩
    simp only [this, Function.comp]

namespace Nat'
open FH.C FH.C86Z
variable {M : PM} {U : Pot M} {F : Fam M 0} {L L' : Label M 0}
def PN (P : PotJ α U) (P' : PotJ β U) : Prop := ∀ a ω G, Jet.pull h (P.val a ω G) = P'.val a ω G
def KN (K : LabelJ α L) (K' : LabelJ β L) : Prop := ∀ ω G θ s, Jet.pull h (K.val ω G θ s) = K'.val ω G θ s
def FN (H : FamJ α F) (H' : FamJ β F) : Prop := ∀ a, KN h (H.lab a) (H'.lab a)
def WN (W : InnerJ α M) (W' : InnerJ β M) : Prop := ∀ Q ω, Jet.pull h (W.wi Q ω) = W'.wi Q ω
variable {h}
variable {W : InnerJ α M} {W' : InnerJ β M} {P : PotJ α U} {P' : PotJ β U} {K : LabelJ α L} {K' : LabelJ β L} {H : FamJ α F} {H' : FamJ β F}

theorem PN.on (p : PN h P P') (X ω G) : Jet.pull h (P.on X ω G) = P'.on X ω G := by
  unfold PotJ.on
  rw [pull_tsum]
  congr 1; funext a
  unfold PotJ.read
  split_ifs
  · exact map_zero _
  · exact p a ω G
theorem ins (w : WN h W W') (p : PN h P P') (Q G ω) : Jet.pull h (insideJ W P Q G ω) = insideJ W' P' Q G ω := by
  unfold insideJ; rw [map_mul, pull_exp, w, p.on]
theorem trial (w : WN h W W') (p : PN h P P') (k : KN h K K') {n : ℕ} (q : Tr M n) (i ω G) :
    Jet.pull h (trialJ W P K q i ω G) = trialJ W' P' K' q i ω G := by
  unfold trialJ
  dsimp only
  rw [pull_ratio]
  congr 1
  · unfold numJ innerNumJ
    rw [pull_int]; congr 1; funext θ
    rw [pull_int]; congr 1; funext γ
    unfold markedJ
    rw [map_mul, map_mul, pull_base, ins w p, k]
  · unfold denJ
    rw [pull_int]; congr 1; funext γ
    exact ins w p _ _ _
theorem excl' (R : ℝ) (G) (A : Jet α) : Jet.pull h (excludeJ L R G A) = excludeJ L R G (Jet.pull h A) := by
  unfold excludeJ; split_ifs
  · exact map_zero _
  · rfl
theorem corr (w : WN h W W') (p : PN h P P') (k : KN h K K') (R ω G) :
    Jet.pull h (correctionJ W P K R ω G) = correctionJ W' P' K' R ω G := by
  unfold correctionJ
  rw [excl', pull_int]; congr 2; funext q
  unfold triesJ
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => trial w p k q i ω G
theorem newP (w : WN h W W') (p : PN h P P') (f : FN h H H') (R b j) : PN h (newPotJ W P H R b j) (newPotJ W' P' H' R b j) :=
  fun a ω G => corr w p (f a.1) R ω G
theorem resN (w : WN h W W') (p : PN h P P') (f : FN h H H') (R b j Q ω G) :
    Jet.pull h (resJ W P H R b j Q ω G) = resJ W' P' H' R b j Q ω G := by
  unfold resJ; rw [map_sub, map_one, pull_exp, map_neg, (newP w p f R b j).on]
theorem choose' {p : Prop} [dp : Decidable p] {K1 : LabelJ α L} {K1' : LabelJ β L} {K2 : LabelJ α L'} {K2' : LabelJ β L'}
    (a : KN h K1 K1') (c : KN h K2 K2') : KN h (chooseJ p K1 K2) (chooseJ p K1' K2') := by
  cases dp with
  | isTrue _ => exact a
  | isFalse _ => exact c
theorem part (w : WN h W W') (p : PN h P P') (f : FN h H H') (R b c₀) (q : Particle F b) :
    KN h (particleJ W P H R b c₀ q) (particleJ W' P' H' R b c₀ q) := by
  cases q with
  | inl a => exact f a
  | inr a =>
    intro ω G θ s
    show Jet.pull h (-correctionJ W P (H.lab a.1) R ω G) = -correctionJ W' P' (H'.lab a.1) R ω G
    rw [map_neg, corr w p (f a.1)]
theorem newF (w : WN h W W') (p : PN h P P') (f : FN h H H') (R b j c₀ ε) : FN h (newFamJ W P H R b j c₀ ε) (newFamJ W' P' H' R b j c₀ ε) := by
  rintro (c | a | ⟨k,a⟩)
  · intro ω G θ s
    show Jet.pull h (Jet.base _ * ∏ i, _) = Jet.base _ * ∏ i, _
    rw [map_mul, pull_base, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    exact part w p f R b c₀ (c.1.2 i) ω G (θ i) fun k => s ⟨i,k⟩
  · exact f a.1
  · refine choose' (fun ω G θ s => ?_) (choose' (fun ω G θ s => ?_) fun ω G q s => ?_)
    · show Jet.pull h (_ * Jet.base _) = _ * Jet.base _
      rw [map_mul, pull_base, f a.1]
    · show Jet.pull h (_ * ∑ i, _) = _ * ∑ i, _
      rw [map_mul, map_sum, f a.1]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, pull_base, resN w p f]
    · show Jet.pull h (excludeJ _ R G (-∑ i, _)) = excludeJ _ R G (-∑ i, _)
      rw [excl', map_neg, map_sum]
      congr 2
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, trial w p (f a.1), resN w p f]

/-- **all stages commute with the restriction** -/
theorem stageN {F₀ : Fam M 0} {H₀ : FamJ α F₀} {H₀' : FamJ β F₀} (w : WN h W W') (f : FN h H₀ H₀') (c : Cst) (R₀ : ℝ) :
    ∀ k, PN h (stageJ W c R₀ H₀ k).pot (stageJ W' c R₀ H₀' k).pot ∧ FN h (stageJ W c R₀ H₀ k).fam (stageJ W' c R₀ H₀' k).fam
  | 0 => ⟨fun a => a.elim,f⟩
  | k+1 => by
    obtain ⟨p,g⟩ := stageN w f c R₀ k
    refine ⟨?_,newF w p g _ _ _ _ _⟩
    rintro (a | a) ω G
    · exact p a ω G
    · exact newP w p g _ _ _ a ω G
end Nat'
#print axioms Nat'.stageN
#print axioms pull_linear
end FH.W13
