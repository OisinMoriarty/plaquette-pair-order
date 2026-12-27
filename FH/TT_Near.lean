/-
TT: every stage potential reads only the weak view (`Edge.ag`) of the history on its support.
No estimate, no local condition and no retained history is assumed: the relation is a local
isomorphism of the path model with itself over the identity.
-/
import FH.TT_Loc
import FH.Clip_Edge
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.AR FH.R6 FH.CN FH.C
open FH.RiskH.Edge (ag glu_loc locC lxC wilocB)
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem ag_symm {X : Finset (RC d J)} {ω ω' : HB d J} (h : ag X ω ω') : ag X ω' ω := FH.RiskH.Edge.ag.symm' h

theorem ag_trans {X : Finset (RC d J)} {ω ω' ω'' : HB d J} (h : ag X ω ω') (k : ag X ω' ω'') : ag X ω ω'' :=
  ⟨fun x t p q c => ⟨(h.1 x t p q c).1.trans (k.1 x t p q c).1,fun a f i u =>
    ((h.1 x t p q c).2 a f i u).trans ((k.1 x t p q c).2 a f i u)⟩,fun x c => (h.2 x c).trans (k.2 x c)⟩

/-- the one-cube kernel reads the weak view, for arbitrary functions -/
theorem near_ker (P : Params) (g : ℝ) (Q : CbB d J) {X : Finset (RC d J)} {G : Finset (MkB d J)}
    (hG : ∀ z ∈ G, 0 < dep Q.1 z.cell) (hX : cls' (d:=d) (J:=J) Q.1 ⊆ X) {ω ω' : HB d J} (H : ag X ω ω')
    (G₁ G₂ : Finset (MkB d J)) {F F' : HB d J → ℂ} (hF : ∀ γ γ', ag X γ γ' → F γ = F' γ') :
    ∫ γ, F γ ∂kerC P g Q.1 G (extC Q.1 ω.1 G₁) = ∫ γ, F' γ ∂kerC P g Q.1 G (extC Q.1 ω'.1 G₂) := by
  classical
  have hl := cb_len Q
  let E : (HB d J → ℂ) → Hs d → ℂ := fun F => Function.extend Subtype.val F 0
  have eE : ∀ F (γ : HB d J), E F γ.1 = F γ := fun F γ => Subtype.val_injective.extend_apply F 0 γ
  have k : ∀ (F : HB d J → ℂ) (μ : Measure (HB d J)), ∫ γ, F γ ∂μ = ∫ γ, E F γ ∂μ.map Subtype.val := by
    intro F μ
    rw [FH.PD.val_emb.integral_map]; simp only [eE]
  rw [k F,k F',FH.CT.Arb.ker_sum P g (Rok_ext Q.1 ω G₁),FH.CT.Arb.ker_sum P g (Rok_ext Q.1 ω' G₂)]
  have dn : ∀ c : Lin Q.1 J d, FH.CT.Arb.den P g Q.1 G (extC Q.1 ω'.1 G₂) c = FH.CT.Arb.den P g Q.1 G (extC Q.1 ω.1 G₁) c := by
    intro c
    unfold FH.CT.Arb.den
    refine congrArg _ (funext fun t => ?_)
    exact (FH.RiskH.Edge.Kf_loc P g hl hG hX H G₁ G₂ c t.2.2 (F:=1) fun _ _ _ => rfl).symm
  simp only [dn]
  refine FH.CT.Arb.eq (fun c => FH.CT.Arb.emb Q.1 G _ c) (fun c => FH.CT.Arb.emb Q.1 G _ c) fun c => ?_
  refine (ae_withDensity_iff (FH.CT.Arb.kf_meas P g c)).2 (Filter.Eventually.of_forall fun t nz => ?_)
  unfold Kf at nz
  have h := Classical.not_not.1 fun h => nz (if_neg h)
  obtain ⟨c',_,a,_⟩ := glu_loc hl hG hX H (G₂:=G₂) c t.2.2 h.1 h.2
  have := hF ⟨_,h.1⟩ ⟨_,c'⟩ a
  rw [← eE F,← eE F'] at this
  exact this

open Classical in
/-- the weak view as a local isomorphism over the identity -/
def near (P : Params) (hor : Bool) {g R₁ R₂ : ℝ} (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J) :
    LocI (pmC d J P hor) (pmC d J P hor) g R₁ R₂ where
  W := (Finset.univ : Finset (RC d J))
  W' := (Finset.univ : Finset (RC d J))
  φ := id
  inj := Function.injective_id.injOn
  img := Finset.image_id
  AR a a' := a' = a
  HR X p p' := ag (d:=d) (J:=J) X p.1 p'.1 ∧ ∀ z : MkB d J, z.cell ∈ X → (z ∈ p.2 ↔ z ∈ p'.2)
  MR G G' := G' = G
  CR Q Q' := Q' = Q
  HRm X X' p p' s u := ⟨(FH.RiskH.Edge.lxC P hor g).amono X X' _ _ s u.1,fun z hz => u.2 z (s hz)⟩
  has X p p' _ u := by
    rw [Finset.image_id]
    exact ⟨fun ⟨z,a,b⟩ => ⟨z,(u.2 z b).1 a,b⟩,fun ⟨z,a,b⟩ => ⟨z,(u.2 z b).2 a,b⟩⟩
  B1 := by rintro _ a ρ rfl _; exact Finset.image_id.symm
  B2 _ _ _ _ _ := Finset.subset_univ _
  bary X _ _ := by rw [Finset.image_id]
  M0 := rfl
  Mu := by rintro _ G _ H rfl rfl; rfl
  cc := by rintro _ Q rfl; exact ⟨Finset.subset_univ _,Finset.image_id.symm⟩
  nT _ _ _ := rfl
  tr := by
    rintro _ a R rfl r₁ r₂ _ k
    have r₃ := h₃.trans r₁
    have r₄ := (by linarith : 200*R ≤ 200*R₂).trans h
    obtain ⟨pr,t⟩ := FH.CT.Trial.transported r₃ r₄ r₄ (SY.translate (0,0) ((0:ℤ):ℝ)) (a : ℝ × ℝ × ℝ) k
    have ea : (SY.translate (0,0) ((0:ℤ):ℝ)).centre a = a := by simp [SY.translate]
    rw [ea] at t
    rw [FH.CT.Tile.pm_list]
    refine ⟨pr,t.mono ?_⟩
    intro q q' g i
    obtain ⟨tb,eq⟩ := g i
    obtain ⟨su,pd⟩ := trialC (d:=d) (J:=J) tb r₃
    refine ⟨Subtype.ext (eq.trans ?_),su,fun z hz => lt_of_lt_of_le (by linarith [tb.s1.1]) (pd z hz).2⟩
    change SY.shiftBox (0,0) ((0:ℤ):ℝ) (q.2 i).1 = _
    have e0 : ∀ n : ℤ, SY.offT 0 n = n := fun n => by unfold SY.offT; omega
    simp [SY.shiftBox,e0]
  adm := by
    rintro _ Q p p' rfl u
    refine iff_of_eq (FH.RiskH.Edge.locC P hor g Q _ p p' (Finset.Subset.refl _) ⟨u.1,?_⟩)
    exact Finset.ext fun z => by
      rw [Finset.mem_filter,Finset.mem_filter]
      exact ⟨fun q => ⟨(u.2 z q.2).1 q.1,q.2⟩,fun q => ⟨(u.2 z q.2).2 q.1,q.2⟩⟩
  wi := by
    rintro _ Q p p' y rfl u
    exact FH.RiskH.Edge.wilocB P hor Q _ y _ _ (Finset.Subset.refl _) u.1
  ker := by
    rintro _ Q X p p' _ G rfl s _ u rfl hG F F' hF
    exact near_ker P g Q hG s u.1 p.2 p'.2 fun γ γ' a => hF γ γ' ⟨a,fun _ _ => Iff.rfl⟩

variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool} {P : Params} {κ g R₁ R₂ : ℝ}

theorem near_fam (h₃ : 3000 ≤ R₁) (h : 200*R₂ ≤ min (d:ℝ) J) :
    FR (near P hor (g:=g) h₃ h) (famC (F0B b ε P hor d J κ g)) (famC (F0B b ε P hor d J κ g)) Eq := by
  classical
  refine ⟨⟨fun a _ => ⟨a,rfl⟩,fun a _ => ⟨a,rfl⟩,fun a b' c p q => p.symm.trans q,fun a b' c p q => p.trans q.symm⟩,?_⟩
  rintro Z _ rfl
  haveI := F0B_prob b ε P hor d J κ g Z
  refine ⟨Finset.subset_univ _,Finset.image_id.symm,?_,rfl,F0B_inside b ε P hor d J κ g Z,?_⟩
  · obtain ⟨x,mx⟩ := Z.2.1
    exact ⟨(x,none),FH.CT.Gate.node_mem.2 mx⟩
  · refine ⟨Eq,Equiv.refl Empty,?_,fun k => Empty.elim k,?_⟩
    · exact ⟨_,inferInstance,_,F0B_prob b ε P hor d J κ g Z,id,id,ME.id,ME.id,Measure.map_id,Measure.map_id,
        Filter.Eventually.of_forall fun _ => rfl⟩
    · rintro θ _ rfl
      refine ⟨rfl,fun s s' _ p p' u y => ?_⟩
      exact FH.RiskH.Edge.f_reads b ε hor P κ Z.1 u.1 θ.1 y
end FH.TT
#print axioms FH.TT.near
#print axioms FH.TT.near_fam
