/-
The jet recursion `C86Z.stageJ` commutes with the restriction to a set of
histories which is kept by the kernels at rate zero (`Cover`). This is the jet form
of `RiskH.NP.Part.Cover.stage`; nothing analytic occurs.
-/
import FH.Clip_NP_General_Stage
import FH.C86Z_Stages
open MeasureTheory FH.C
noncomputable section
namespace RQ
open FH Classical FH.C86Z FH.W13 FH.RiskH.NP.Part FH.RiskH.Part
open FH.RiskH.Audit (Raw group passing present admission bundle fresh)

variable {M : PM} {α : Type} {S : Set M.Hist} {U : Pot M} {F : Fam M 0} {L : Label M 0}

def resW (S : Set M.Hist) (W : InnerJ α M) : InnerJ α (keep M S) := ⟨fun Q ω => W.wi Q ω.1⟩
def resP (S : Set M.Hist) (P : PotJ α U) : PotJ α (pot S U) := ⟨fun a ω => P.val a ω.1⟩
def resL (S : Set M.Hist) (K : LabelJ α L) : LabelJ α (lab S L) := ⟨fun ω => K.val ω.1⟩
def resF (S : Set M.Hist) (H : FamJ α F) : FamJ α (fam S F) := ⟨fun a => resL S (H.lab a)⟩

/-- potential, family and their jets together -/
abbrev Pack (α : Type) (M : PM) := Σ s : Pot M × Fam M 0, StateJ α s
def resS (S : Set M.Hist) (x : Pack α M) : Pack α (keep M S) :=
  ⟨(pot S x.1.1,fam S x.1.2),⟨resP S x.2.pot,resF S x.2.fam⟩⟩

variable [Fintype α] {E : M.Ext → Prop} (h : Cover M 0 S E)
  (W : InnerJ α M) (P : PotJ α U) (K : LabelJ α L) (H : FamJ α F)
include h

theorem den (Q : M.Cb) (e : M.Ext) (he : E e) : denJ (resW S W) (resP S P) Q e = denJ W P Q e := by
  funext u
  exact h.ker_int he Q ∅ fun ω => insideJ W P Q ∅ ω u

theorem inner {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) (he : E e) (θ : L.Θ) :
    innerNumJ (resW S W) (resP S P) (resL S K) q i e θ = innerNumJ W P K q i e θ := by
  funext u
  exact h.ker_int he (q.2 i) (L.marks θ.1) fun ω => markedJ W P K q i θ ω u

theorem num {n : ℕ} (q : Tr M n) (i : Fin n) (e : M.Ext) (he : E e) :
    numJ (resW S W) (resP S P) (resL S K) q i e = numJ W P K q i e := by
  unfold numJ
  exact congrArg (intJ L.π) (funext fun θ => inner h W P K q i e he θ)

theorem trial {n : ℕ} (q : Tr M n) (i : Fin n) (ω : S) (G : ML M) :
    trialJ (resW S W) (resP S P) (resL S K) q i ω G = trialJ W P K q i ω.1 G := by
  have he : E (M.ext (q.2 i) ω.1 G) := h.take _ _ _ ω.2
  change ratioJ (M.adm 0 (q.2 i) (M.ext (q.2 i) ω.1 G)) (numJ (resW S W) (resP S P) (resL S K) q i (M.ext (q.2 i) ω.1 G))
    (denJ (resW S W) (resP S P) (q.2 i) (M.ext (q.2 i) ω.1 G)) = _
  rw [num h W P K q i _ he,den h W P _ _ he]
  rfl

theorem correction (R : ℝ) (ω : S) (G : ML M) :
    correctionJ (resW S W) (resP S P) (resL S K) R ω G = correctionJ W P K R ω.1 G := by
  have e : triesJ (resW S W) (resP S P) (resL S K) ω G = triesJ W P K (n := M.nT 0 R) ω.1 G :=
    funext fun q => Finset.sum_congr rfl fun i _ => trial h W P K q i ω G
  exact congrArg (fun f => excludeJ L R G (intJ (M.trLaw L.anchor R (M.nT 0 R)) f)) e

theorem residual (R : ℝ) (b j : ℕ) (Q : M.Cb) (ω : S) (G : ML M) :
    resJ (resW S W) (resP S P) (resF S H) R b j Q ω G = resJ W P H R b j Q ω.1 G := by
  have e : ∀ a : {a : F.ι // Elig b (F.lab a)},
      (newPotJ (resW S W) (resP S P) (resF S H) R b j).read (M.cells Q) ω G a =
        (newPotJ W P H R b j).read (M.cells Q) ω.1 G a := by
    intro a
    have c := correction h W P (H.lab a.1) R ω G
    by_cases d : Disjoint (M.B (F.lab a.1).anchor (4*R)) (M.cells Q)
    · exact (if_pos d).trans (if_pos d).symm
    · exact (if_neg d).trans (c.trans (if_neg d).symm)
  have e' : (newPotJ (resW S W) (resP S P) (resF S H) R b j).on (M.cells Q) ω G =
      (newPotJ W P H R b j).on (M.cells Q) ω.1 G := congrArg sumJ (funext e)
  exact congrArg (fun A : Jet α => 1 - expJ (-A)) e'
omit h

/-! ### bundles -/

abbrev LB (α : Type) (M : PM) := Σ L : Label M 0, LabelJ α L
def rB (S : Set M.Hist) (x : LB α M) : LB α (keep M S) := ⟨lab S x.1,resL S x.2⟩

structure FB (α : Type) (M : PM) where
  ι : Type
  ct : Countable ι
  l : ι → LB α M
structure PB (α : Type) (M : PM) where
  ι : Type
  ct : Countable ι
  sup : ι → Finset M.Cell
  val : ι → M.Hist → ML M → Fld → ℂ
  gen : ι → ℕ
  jet : ι → M.Hist → ML M → Jet α

def toF (F : Fam M 0) (H : FamJ α F) : FB α M := ⟨F.ι,F.ct,fun a => ⟨F.lab a,H.lab a⟩⟩
def toP (U : Pot M) (P : PotJ α U) : PB α M := ⟨U.ι,U.ct,U.sup,U.val,U.gen,P.val⟩
def out (x : Pack α M) : PB α M × FB α M := (toP x.1.1 x.2.pot,toF x.1.2 x.2.fam)
def back (y : PB α M × FB α M) : Pack α M :=
  letI := y.1.ct
  letI := y.2.ct
  ⟨(⟨y.1.ι,y.1.sup,y.1.val,y.1.gen⟩,⟨y.2.ι,fun a => (y.2.l a).1⟩),⟨⟨y.1.jet⟩,⟨fun a => (y.2.l a).2⟩⟩⟩
omit [Fintype α] in
theorem back_out (x : Pack α M) : back (out x) = x := rfl

omit [Fintype α] in
theorem lb_ext {A : Finset M.Cell} {m : ℕ} {Θ₀ : Type} {_ : MeasurableSpace Θ₀} {π : Measure Θ₀} {k : Θ₀ → ML M}
    {nF : Type} {_ : Fintype nF} {x : nF → M.Pt} {r : nF → ℝ} {a : ℝ}
    {f f' : M.Hist → ML M → Θ₀ → (∀ i, Tr M (M.nT 0 (r i))) → Fld → ℂ}
    {v v' : M.Hist → ML M → Θ₀ → (∀ i, Tr M (M.nT 0 (r i))) → Jet α} (e : f = f') (e' : v = v') :
    (⟨⟨A,m,Θ₀,π,k,nF,x,r,f,a⟩,⟨v⟩⟩ : LB α M) = ⟨⟨A,m,Θ₀,π,k,nF,x,r,f',a⟩,⟨v'⟩⟩ := by
  subst e e'; rfl

/-- a cluster made of labels with their jets -/
def pack {n : ℕ} (A : Finset M.Cell) (p : Fin n → LB α M) : LB α M :=
  ⟨bundle A fun i => (p i).1,⟨fun ω G θ s => Jet.base (n.factorial : ℂ)⁻¹ *
    ∏ i, (p i).2.val ω G (θ i) (fun k => s ⟨i,k⟩)⟩⟩

variable (R : ℝ) (b j : ℕ) (c₀ ε : ℝ)

def part (p : Particle F b) : LB α M := ⟨p.asLabel U F R b c₀,particleJ W P H R b c₀ p⟩

omit [Fintype α] in
theorem choose_eq {L L' : Label M 0} (p : Prop) [d : Decidable p] (K : LabelJ α L) (K' : LabelJ α L') :
    (⟨if p then L else L',chooseJ p K K'⟩ : LB α M) = if p then ⟨L,K⟩ else ⟨L',K'⟩ := by
  cases d <;> rfl

def freshB (T : Raw F b → Prop) : FB α M where
  ι := {a : Raw F b // T a} ⊕ {a : F.ι // ¬ Elig b (F.lab a)} ⊕ (Fin 3 × {a : F.ι // Elig b (F.lab a)})
  ct := inferInstance
  l
    | .inl c => pack (Finset.univ.biUnion fun i => tS R b (c.1.2 i).lab) fun i => part W P H R b c₀ (c.1.2 i)
    | .inr (.inl a) => ⟨F.lab a.1,H.lab a.1⟩
    | .inr (.inr (k,a)) => if k = 0 then ⟨_,failedJ R b (H.lab a.1)⟩ else
        if k = 1 then ⟨_,trueResJ W P H R b j ε (H.lab a.1)⟩ else ⟨_,dumResJ W P H R b j c₀ ε (H.lab a.1)⟩

theorem presentB : toF (newFam U F R b j c₀ ε) (newFamJ W P H R b j c₀ ε) =
    freshB W P H R b j c₀ ε (passing F R b) := by
  unfold toF freshB newFam
  congr 1
  funext p
  rcases p with c|a|⟨k,a⟩
  · rfl
  · rfl
  · refine (choose_eq (k=0) _ _).trans ?_
    dsimp only
    split_ifs with q q'
    · rfl
    · exact (choose_eq (k=1) _ _).trans (if_pos q')
    · exact (choose_eq (k=1) _ _).trans (if_neg q')

include h
theorem part_res (p : Particle F b) :
    part (F:=fam S F) (resW S W) (resP S P) (resF S H) R b c₀ p = rB S (part W P H R b c₀ p) := by
  rcases p with a|a
  · rfl
  refine lb_ext ?_ ?_
  · funext ω G _ _ y
    exact congrArg Neg.neg (h.term U R (F.lab a.1) ω G y)
  · funext ω G _ _
    exact congrArg Neg.neg (correction h W P (H.lab a.1) R ω G)

theorem true_res : (⟨C.trueRes (pot S U) (fam S F) R b j ε (lab S L),
    trueResJ (resW S W) (resP S P) (resF S H) R b j ε (resL S K)⟩ : LB α (keep M S)) =
      rB S ⟨C.trueRes U F R b j ε L,trueResJ W P H R b j ε K⟩ := by
  have e1 : ∀ (Q : M.Cb) y (ω : S) G, C.resF (pot S U) (fam S F) R b j Q y ω G = C.resF U F R b j Q y ω.1 G :=
    fun Q y ω G => h.res U F R b j Q y ω G
  have e2 := residual h W P H R b j
  refine lb_ext ?_ ?_
  · funext ω G θ s y
    refine congrArg (fun z : ℂ => L.f ω.1 G θ.1 s y * z) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun z : ℂ => _ * z) (e1 _ y ω G)
  · funext ω G θ s
    refine congrArg (fun z : Jet α => K.val ω.1 G θ.1 s * z) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg (fun z : Jet α => _ * z) (e2 _ ω G)

theorem dum_res : (⟨C.dumRes (pot S U) (fam S F) R b j c₀ ε (lab S L),
    dumResJ (resW S W) (resP S P) (resF S H) R b j c₀ ε (resL S K)⟩ : LB α (keep M S)) =
      rB S ⟨C.dumRes U F R b j c₀ ε L,dumResJ W P H R b j c₀ ε K⟩ := by
  have e1 : ∀ (Q : M.Cb) y (ω : S) G, C.resF (pot S U) (fam S F) R b j Q y ω G = C.resF U F R b j Q y ω.1 G :=
    fun Q y ω G => h.res U F R b j Q y ω G
  have e2 := residual h W P H R b j
  refine lb_ext ?_ ?_
  · funext ω G q s y
    refine congrArg (fun z : ℂ => excl L R ω.1 G (-z)) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg₂ (fun a b : ℂ => a * b) (h.ratio U L y q i ω G) (e1 _ y ω G)
  · funext ω G q s
    refine congrArg (fun z : Jet α => excludeJ L R G (-z)) (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg₂ (fun a b : Jet α => a * b) (trial h W P K q i ω G) (e2 _ ω G)

theorem next : freshB (resW S W) (resP S P) (resF S H) R b j c₀ ε (passing (fam S F) R b) =
    ⟨_,(freshB W P H R b j c₀ ε (passing F R b)).ct,fun a => rB S ((freshB W P H R b j c₀ ε (passing F R b)).l a)⟩ := by
  rw [FH.RiskH.NP.Part.admission]
  unfold freshB
  congr 1
  funext p
  rcases p with c|a|⟨k,a⟩
  · have ht (a : Particle F b) :
        tS R b (Particle.lab (F:=fam S F) (W:=b) a) = tS R b a.lab := by cases a <;> rfl
    have e : (fun i => part (F:=fam S F) (resW S W) (resP S P) (resF S H) R b c₀ (c.1.2 i)) =
        fun i => rB S (part W P H R b c₀ (c.1.2 i)) := funext fun i => part_res h W P H R b c₀ _
    exact congrArg₂ (pack (M:=keep M S)) (Finset.biUnion_congr rfl fun i _ => ht _) e
  · rfl
  · dsimp only
    split_ifs
    · rfl
    · exact true_res h W P (H.lab a.1) H R b j ε
    · exact dum_res h W P (H.lab a.1) H R b j c₀ ε

/-- one stage -/
theorem step : (⟨_,stepJ (resW S W) (resP S P) (resF S H) R b j c₀ ε⟩ : Pack α (keep M S)) =
    resS S ⟨_,stepJ W P H R b j c₀ ε⟩ := by
  refine (back_out _).symm.trans (Eq.trans (congrArg back ?_) (back_out _))
  refine Prod.ext ?_ ?_
  · change toP _ _ = toP _ _
    have e1 : (Vpot (pot S U) (fam S F) R b j).val = (pot S (Vpot U F R b j)).val := by
      funext a ω G y
      exact h.term U R (F.lab a.1) ω G y
    have e2 : (newPotJ (resW S W) (resP S P) (resF S H) R b j).val = (resP S (newPotJ W P H R b j)).val := by
      funext a ω G
      exact correction h W P (H.lab a.1) R ω G
    unfold toP
    congr 1
    · funext a
      rcases a with a|a
      · rfl
      · exact congrFun e1 a
    · funext a
      rcases a with a|a
      · rfl
      · exact congrFun e2 a
  · change toF _ _ = toF (fam S (newFam U F R b j c₀ ε)) (resF S (newFamJ W P H R b j c₀ ε))
    refine (presentB (resW S W) (resP S P) (resF S H) R b j c₀ ε).trans ?_
    rw [next h W P H R b j c₀ ε]
    have e := presentB W P H R b j c₀ ε
    exact (congrArg (fun x : FB α M => (⟨x.ι,x.ct,fun a => rB S (x.l a)⟩ : FB α (keep M S))) e).symm

/-- **the jet recursion on the retained histories is the restriction of the full one** -/
theorem stages (c : Cst) (R₀ : ℝ) (k : ℕ) :
    (⟨stage c R₀ (fam S F) k,stageJ (resW S W) c R₀ (resF S H) k⟩ : Pack α (keep M S)) =
      resS S ⟨stage c R₀ F k,stageJ W c R₀ H k⟩ := by
  induction k with
  | zero =>
    refine (back_out _).symm.trans (Eq.trans (congrArg back ?_) (back_out _))
    refine Prod.ext ?_ rfl
    change toP _ _ = toP _ _
    unfold toP
    congr 1 <;> funext a <;> exact a.elim
  | succ k ih =>
    refine (congrArg (fun x : Pack α (keep M S) => (⟨_,stepJ (resW S W) x.2.pot x.2.fam (c.Rj R₀ k) (2^k) k c.c₀ (c.eps R₀ k)⟩ :
      Pack α (keep M S))) ih).trans ?_
    exact step h W _ _ _ _ _ _ _
end RQ
#print axioms RQ.stages
