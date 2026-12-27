/-
FH.W14_Twist. The jet recursion `C86Z.stageJ` reads neither the densities w, wi, wo of the path model nor the functions f of
the labels. So for two models that differ only in w, wi, wo and two start families that differ only in f, the jets, supports,
marks and laws of all stages are the same (`twist`). Nothing analytic occurs.
-/
import FH.RQ_Jets
import FH.W14_Sum
open MeasureTheory FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W14.Twist
open FH Classical FH.C86Z FH.W13 FH.RiskH.NP.Part FH.RiskH.Part RQ
open FH.RiskH.Audit (Raw group passing present admission bundle fresh)

/-- other densities -/
abbrev tw (M : PM) (w : Fld → M.Hist → ℂ) (wi wo : M.Cb → Fld → M.Hist → ℂ) : PM := { M with w := w, wi := wi, wo := wo }

variable {M : PM} {α : Type} {w : Fld → M.Hist → ℂ} {wi wo : M.Cb → Fld → M.Hist → ℂ} {U : Pot M} {F : Fam M 0} {L : Label M 0}

abbrev Fn (L : Label M 0) := M.Hist → ML M → L.Θ₀ → (∀ i, Tr M (M.nT 0 (L.r i))) → Fld → ℂ
def tL (w wi wo) (L : Label M 0) (φ : Fn L) : Label (tw M w wi wo) 0 := ⟨L.S,L.m,L.Θ₀,L.π₀,L.marks,L.nF,L.x,L.r,φ,L.A⟩
def tF (w wi wo) (F : Fam M 0) (φ : ∀ a, Fn (F.lab a)) : Fam (tw M w wi wo) 0 := ⟨F.ι,fun a => tL w wi wo (F.lab a) (φ a)⟩
def tP (w wi wo) (U : Pot M) (ψ : U.ι → M.Hist → ML M → Fld → ℂ) : Pot (tw M w wi wo) := ⟨U.ι,U.sup,ψ,U.gen⟩
def jW (w wi wo) (W : InnerJ α M) : InnerJ α (tw M w wi wo) := ⟨W.wi⟩
def jP (P : PotJ α U) (ψ : U.ι → M.Hist → ML M → Fld → ℂ) : PotJ α (tP w wi wo U ψ) := ⟨P.val⟩
def jL (K : LabelJ α L) (φ : Fn L) : LabelJ α (tL w wi wo L φ) := ⟨K.val⟩
def jF (H : FamJ α F) (φ : ∀ a, Fn (F.lab a)) : FamJ α (tF w wi wo F φ) := ⟨fun a => jL (H.lab a) (φ a)⟩
def tB (w wi wo) (x : LB α M) (φ : Fn x.1) : LB α (tw M w wi wo) := ⟨tL w wi wo x.1 φ,jL x.2 φ⟩
def tS' (w wi wo) (x : Pack α M) (ψ : x.1.1.ι → M.Hist → ML M → Fld → ℂ) (φ : ∀ a, Fn (x.1.2.lab a)) : Pack α (tw M w wi wo) := ⟨(tP w wi wo x.1.1 ψ,tF w wi wo x.1.2 φ),⟨jP x.2.pot ψ,jF x.2.fam φ⟩⟩

variable [Fintype α] (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L) (H : FamJ α F) (ψ : U.ι → M.Hist → ML M → Fld → ℂ)
  (φ : ∀ a, Fn (F.lab a)) (R : ℝ) (b j : ℕ) (c₀ ε : ℝ)

theorem corr (φ : Fn L) (ω : M.Hist) (G : ML M) :
    correctionJ (jW w wi wo W) (jP P ψ) (jL K φ) R ω G = correctionJ W P K R ω G := rfl
theorem resi (Q : M.Cb) (ω : M.Hist) (G : ML M) :
    resJ (jW w wi wo W) (jP P ψ) (jF H φ) R b j Q ω G = resJ W P H R b j Q ω G := rfl

theorem part_tw (p : Particle F b) : ∃ f, RQ.part (F := tF w wi wo F φ) (jW w wi wo W) (jP P ψ) (jF H φ) R b c₀ p = tB w wi wo (RQ.part W P H R b c₀ p) f := by
  rcases p with a|a
  · exact ⟨φ a,rfl⟩
  · exact ⟨_,rfl⟩

theorem pass : passing (tF w wi wo F φ) R b = passing F R b := by
  have hs (p : Particle F b) : (Particle.lab (F := tF w wi wo F φ) (W := b) p).S = p.lab.S := by cases p <;> rfl
  have ht (p : Particle F b) : tS R b (Particle.lab (F := tF w wi wo F φ) (W := b) p) = tS R b p.lab := by cases p <;> rfl
  have hu (p : Particle F b) : Particle.tru (F := tF w wi wo F φ) (W := b) p = p.tru := by cases p <;> rfl
  funext c
  dsimp only [passing]
  simp only [hs,ht,hu]

theorem ite_tB (p : Prop) [d : Decidable p] {A B : LB α M} {A' B' : LB α (tw M w wi wo)} (h : ∃ f, A' = tB w wi wo A f) (h' : ∃ f, B' = tB w wi wo B f) :
    ∃ f, (if p then A' else B') = tB w wi wo (if p then A else B) f := by
  cases d with
  | isTrue _ => exact h
  | isFalse _ => exact h'

theorem pack_tw {n : ℕ} (A : Finset M.Cell) (p : Fin n → LB α M) (f : ∀ i, Fn (p i).1) :
    ∃ g, pack (M := tw M w wi wo) A (fun i => tB w wi wo (p i) (f i)) = tB w wi wo (pack A p) g := ⟨_,rfl⟩

set_option maxHeartbeats 1600000 in
theorem nxt : ∃ f : ∀ a, Fn ((freshB W P H R b j c₀ ε (passing F R b)).l a).1, freshB (jW w wi wo W) (jP P ψ) (jF H φ) R b j c₀ ε (passing (tF w wi wo F φ) R b) =
    (⟨_,(freshB W P H R b j c₀ ε (passing F R b)).ct,fun a => tB w wi wo ((freshB W P H R b j c₀ ε (passing F R b)).l a) (f a)⟩ : FB α (tw M w wi wo)) := by
  have key : ∀ a, ∃ f : Fn ((freshB W P H R b j c₀ ε (passing F R b)).l a).1, (freshB (jW w wi wo W) (jP P ψ) (jF H φ) R b j c₀ ε (passing F R b)).l a =
      tB w wi wo ((freshB W P H R b j c₀ ε (passing F R b)).l a) f := by
    rintro (c|a|⟨k,a⟩)
    · choose f hf using fun i => part_tw W P H ψ φ R b c₀ (c.1.2 i)
      obtain ⟨g,hg⟩ := pack_tw (w := w) (wi := wi) (wo := wo) (Finset.univ.biUnion fun i => tS R b (c.1.2 i).lab) (fun i => RQ.part W P H R b c₀ (c.1.2 i)) f
      refine ⟨g,Eq.trans ?_ hg⟩
      have ht (a : Particle F b) : tS R b (Particle.lab (F := tF w wi wo F φ) (W := b) a) = tS R b a.lab := by cases a <;> rfl
      exact congrArg₂ (pack (M := tw M w wi wo)) (Finset.biUnion_congr rfl fun i _ => ht _) (funext hf)
    · exact ⟨φ a.1,rfl⟩
    · exact ite_tB _ ⟨_,rfl⟩ (ite_tB _ ⟨_,rfl⟩ ⟨_,rfl⟩)
  choose f hf using key
  refine ⟨f,?_⟩
  rw [pass]
  exact congrArg (fun l => (⟨_,(freshB W P H R b j c₀ ε (passing F R b)).ct,l⟩ : FB α (tw M w wi wo))) (funext hf)

set_option maxHeartbeats 1600000 in
theorem step_tw : ∃ ψ' φ', (⟨_,stepJ (jW w wi wo W) (jP P ψ) (jF H φ) R b j c₀ ε⟩ : Pack α (tw M w wi wo)) =
    tS' w wi wo ⟨_,stepJ W P H R b j c₀ ε⟩ ψ' φ' := by
  obtain ⟨f,hf⟩   := nxt (w := w) (wi := wi) (wo := wo) W P H ψ φ R b j c₀ ε
  have e := presentB W P H R b j c₀ ε
  have e' := (presentB (jW w wi wo W) (jP P ψ) (jF H φ) R b j c₀ ε).trans hf
  have k : ∀ X : FB α M, toF (newFam U F R b j c₀ ε) (newFamJ W P H R b j c₀ ε) = X → ∀ f : ∀ a, Fn (X.l a).1,
      ∃ φ', (⟨X.ι,X.ct,fun a => tB w wi wo (X.l a) (f a)⟩ : FB α (tw M w wi wo)) =
        toF (tF w wi wo (newFam U F R b j c₀ ε) φ') (jF (newFamJ W P H R b j c₀ ε) φ') := by
    rintro X rfl f; exact ⟨f,rfl⟩
  obtain ⟨φ',h⟩ := k _ e f
  refine ⟨fun a => match a with
    | .inl a => ψ a
    | .inr a => (Vpot (tP w wi wo U ψ) (tF w wi wo F φ) R b j).val a,φ',?_⟩
  refine (back_out _).symm.trans (Eq.trans (congrArg back (Prod.ext ?_ (e'.trans h))) (back_out _))
  change toP _ _ = toP _ _
  unfold toP
  congr 1 <;> · funext a; rcases a with a|a <;> rfl

set_option maxHeartbeats 1600000 in
/-- **all stages** -/
theorem twist (c : Cst) (R₀ : ℝ) (k : ℕ) : ∃ ψ φ',
    (⟨stage c R₀ (tF w wi wo F φ) k,stageJ (jW w wi wo W) c R₀ (jF H φ) k⟩ : Pack α (tw M w wi wo)) = tS' w wi wo ⟨stage c R₀ F k,stageJ W c R₀ H k⟩ ψ φ' := by
  induction k with
  | zero =>
    refine ⟨fun a => a.elim,φ,(back_out _).symm.trans (Eq.trans (congrArg back (Prod.ext ?_ rfl)) (back_out _))⟩
    change toP _ _ = toP _ _
    unfold toP
    congr 1 <;> (funext a; cases a)
  | succ k ih =>
    obtain ⟨ψ,φ₁,ih⟩ := ih
    obtain ⟨ψ',φ',h⟩ := step_tw (w := w) (wi := wi) (wo := wo) W (stageJ W c R₀ H k).pot (stageJ W c R₀ H k).fam ψ φ₁ (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k)
    exact ⟨ψ',φ',(congrArg (fun x : Pack α (tw M w wi wo) => (⟨_,stepJ (jW w wi wo W) x.2.pot x.2.fam (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k)⟩ :
      Pack α (tw M w wi wo))) ih).trans h⟩

/-! ### the sum over the lists -/
open FH.W14.Rel (zJ liJ mk)
/-- the sum, as a function of a pack -/
def zP (wJ : M.Hist → Jet α) (x : Pack α M) : Jet α := zJ wJ x.2.pot x.2.fam

theorem zP_tw (wJ : M.Hist → Jet α) (x : Pack α M) (ψ : x.1.1.ι → M.Hist → ML M → Fld → ℂ) (φ : ∀ a, Fn (x.1.2.lab a)) : zP (M := tw M w wi wo) wJ (tS' w wi wo x ψ φ) = zP wJ x := rfl

theorem zP_keep {S : Set M.Hist} {E : M.Ext → Prop} (h : Cover M 0 S E) (wJ : M.Hist → Jet α) (x : Pack α M) :
    zP (M := keep M S) (fun ω => wJ ω.1) (resS S x) = zP wJ x := by
  unfold zP zJ
  refine congrArg sumJ (funext fun n => congrArg (_ * ·) (congrArg sumJ (funext fun A => ?_)))
  unfold liJ
  by_cases hd : Pairwise fun i j => Disjoint (x.1.2.lab (A i)).S (x.1.2.lab (A j)).S
  · refine (if_pos hd).trans (Eq.trans ?_ (if_pos hd).symm)
    refine congrArg (intJ _) (funext fun θ => funext fun u => ?_)
    exact int_val h.ms (h.mu _) fun ω => (wJ ω * expJ (x.2.pot.on Finset.univ ω (mk A θ)) *
      ∏ i, (x.2.fam.lab (A i)).val ω (mk A θ) (θ i).1 (θ i).2) u
  · exact (if_neg hd).trans (if_neg hd).symm

#print axioms twist
#print axioms zP_keep
end FH.W14.Twist
