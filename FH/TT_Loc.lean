/-
TT: **the translation as a local isomorphism of the torus path model with itself**. The window is any
ball of radius less than about an eighth of the periods, in any position; the map is the global one.
-/
import FH.TT_Int
import FH.TT_Adm
import FH.CT_Cubes
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6 FH.CN
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)}

theorem cdf_flat {p : ℝ} (hp : 0 < p) {x : ℝ} (h : |x| < p/2) : cdf p x = x := by
  have : round (x/p) = 0 := by
    rw [round_eq_zero_iff]
    have a := abs_lt.1 h
    constructor
    · rw [le_div_iff₀ hp]; linarith
    · rw [div_lt_iff₀ hp]; linarith
  unfold cdf; rw [this]; simp
theorem cdf_mod {p : ℝ} (x : ℝ) : ∃ k : ℤ, x = cdf p x + p*k := ⟨round (x/p),by unfold cdf; ring⟩

/-- one coordinate of the barycentre, computed from any centre -/
theorem bary_one {A : Type} {X : Finset A} {f : A → ℝ} {p a η : ℝ} (hp : 0 < p) {x₀ : A} (h₀ : x₀ ∈ X)
    (hη : 4*η < p) (h : ∀ x ∈ X, |cdf p (f x - a)| ≤ η) :
    ∃ k : ℤ, f x₀ + (∑ x ∈ X, cdf p (f x - f x₀))/X.card = a + (∑ x ∈ X, cdf p (f x - a))/X.card + p*k := by
  obtain ⟨k,hk⟩ := cdf_mod (p:=p) (f x₀ - a)
  have e : ∀ x ∈ X, cdf p (f x - f x₀) = cdf p (f x - a) - cdf p (f x₀ - a) := by
    intro x hx
    obtain ⟨l,hl⟩ := cdf_mod (p:=p) (f x - a)
    have q : f x - f x₀ = (cdf p (f x - a) - cdf p (f x₀ - a)) + p*((l-k:ℤ):ℝ) := by
      push_cast; linear_combination hl - hk
    rw [q,cdf_per hp.ne']
    refine cdf_flat hp ?_
    have u := abs_le.1 (h x hx); have v := abs_le.1 (h x₀ h₀)
    rw [abs_lt]; constructor <;> linarith [u.1,u.2,v.1,v.2]
  have n : (X.card:ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨x₀,h₀⟩).ne'
  refine ⟨k,?_⟩
  rw [Finset.sum_congr rfl e,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,sub_div,
    mul_div_cancel_left₀ _ n]
  linear_combination hk

/-- corresponding centres -/
def AR (w : Site) (c : Fin (J+1)) (d : ℕ) (a a' : ℝ × ℝ × ℝ) : Prop :=
  ∃ m n l : ℤ, a' = sh3 (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l) a

theorem bary_ball {a₀ : ℝ × ℝ × ℝ} {ρ : ℝ} (h₁ : 4*(ρ+1/2) < d) (h₂ : 4*(ρ+1/2) < J)
    {X : Finset (RC d J)} (s : X ⊆ Bl a₀ ρ) (n : X.Nonempty) :
    ∃ k₁ k₂ k₃ : ℤ, baryC X = (a₀.1+(∑ x ∈ X, cdf d ((pos x).1-a₀.1))/X.card+d*k₁,
      a₀.2.1+(∑ x ∈ X, cdf d ((pos x).2.1-a₀.2.1))/X.card+d*k₂,
      a₀.2.2+(∑ x ∈ X, cdf J ((pos x).2.2-a₀.2.2))/X.card+J*k₃) := by
  have b : ∀ x ∈ X, dP d J (pos x) a₀ ≤ ρ+1/2 := fun x hx => (Finset.mem_filter.1 (s hx)).2
  obtain ⟨k₁,e₁⟩ := bary_one (f:=fun x : RC d J => (pos x).1) (a:=a₀.1) dpos n.choose_spec h₁
    fun x hx => (le_max_left _ _).trans (b x hx)
  obtain ⟨k₂,e₂⟩ := bary_one (f:=fun x : RC d J => (pos x).2.1) (a:=a₀.2.1) dpos n.choose_spec h₁
    fun x hx => ((le_max_left _ _).trans (le_max_right _ _)).trans (b x hx)
  obtain ⟨k₃,e₃⟩ := bary_one (f:=fun x : RC d J => (pos x).2.2) (a:=a₀.2.2) dpos n.choose_spec h₂
    fun x hx => ((le_max_right _ _).trans (le_max_right _ _)).trans (b x hx)
  refine ⟨k₁,k₂,k₃,?_⟩
  rw [baryC,dif_pos n]
  exact Prod.ext e₁ (Prod.ext e₂ e₃)

theorem img_ball (w : Site) (c : Fin (J+1)) (a : ℝ × ℝ × ℝ) (m n l : ℤ) (ρ : ℝ) :
    Bl (d:=d) (J:=J) (sh3 (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l) a) ρ = (Bl a ρ).image (rc w c) := by
  ext y
  obtain ⟨z,rfl⟩ := (rc w c).surjective y
  rw [ball_rc,Finset.mem_image]
  exact ⟨fun h => ⟨z,h,rfl⟩,fun ⟨u,h,e⟩ => (rc w c).injective e ▸ h⟩

theorem bary_rc {a₀ : ℝ × ℝ × ℝ} {ρ : ℝ} (h₁ : 4*(ρ+1/2) < d) (h₂ : 4*(ρ+1/2) < J)
    {X : Finset (RC d J)} (s : X ⊆ Bl a₀ ρ) (n : X.Nonempty) :
    AR w c d (baryC X) (baryC (X.image (rc w c))) := by
  obtain ⟨k₁,k₂,k₃,e⟩ := bary_ball h₁ h₂ s n
  let a₁ := sh3 (w.1+d*0,w.2+d*0) (-(c.val:ℤ)+J*0) a₀
  have s' : X.image (rc w c) ⊆ Bl a₁ ρ := by
    rw [img_ball]; exact Finset.image_subset_image s
  obtain ⟨l₁,l₂,l₃,f⟩ := bary_ball h₁ h₂ s' (n.image _)
  rw [Finset.card_image_of_injective _ (rc w c).injective,Finset.sum_image fun x _ y _ h => (rc w c).injective h,
    Finset.sum_image fun x _ y _ h => (rc w c).injective h,Finset.sum_image fun x _ y _ h => (rc w c).injective h] at f
  have g := fun x : RC d J => cdf_rel w c x a₀ 0 0 0
  have g₁ : ∀ x : RC d J, cdf d ((pos (rc w c x)).1-a₁.1) = cdf d ((pos x).1-a₀.1) := fun x => (g x).1
  have g₂ : ∀ x : RC d J, cdf d ((pos (rc w c x)).2.1-a₁.2.1) = cdf d ((pos x).2.1-a₀.2.1) := fun x => (g x).2.1
  have g₃ : ∀ x : RC d J, cdf J ((pos (rc w c x)).2.2-a₁.2.2) = cdf J ((pos x).2.2-a₀.2.2) := fun x => (g x).2.2
  simp only [g₁,g₂,g₃] at f
  refine ⟨l₁-k₁,l₂-k₂,l₃-k₃,?_⟩
  rw [e,f]
  unfold sh3
  simp only [a₁,sh3]
  push_cast
  exact Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) (by dsimp only; ring))

/-- **the translation is a local isomorphism**, whatever seams the window crosses -/
def iso (w : Site) (c : Fin (J+1)) (P : Params) (hor : Bool) {g R₁ R₂ : ℝ} (h₃ : 3000 ≤ R₁)
    (h : 200*R₂ ≤ min (d:ℝ) J) (a₀ : ℝ × ℝ × ℝ) {ρ : ℝ} (h₁ : 4*(ρ+1/2) < d) (h₂ : 4*(ρ+1/2) < J) :
    LocI (pmC d J P hor) (pmC d J P hor) g R₁ R₂ where
  W := Bl (d:=d) (J:=J) a₀ ρ
  W' := (Finset.image (β:=RC d J) (rc w c) (Bl (d:=d) (J:=J) a₀ ρ) : Finset (RC d J))
  φ := rc w c
  inj := (rc w c).injective.injOn
  img := congrArg (fun i => @Finset.image _ _ i (rc w c) _) (Subsingleton.elim _ _)
  AR := AR w c d
  HR _ p p' := Rot w c p.1.1 p'.1.1 ∧ MR w c p.2 p'.2
  MR := MR w c
  CR Q Q' := cls' (d:=d) (J:=J) Q.1 ⊆ Bl a₀ ρ ∧ Sh d w c Q.1 Q'.1
  HRm _ _ _ _ _ u := u
  has X p p' _ u := by
    refine u.2.has_iff.trans ?_
    exact iff_of_eq (congrArg (fun S : Finset (RC d J) => ∃ z ∈ p'.2, z.cell ∈ S)
      (congrArg (fun i => @Finset.image (RC d J) (RC d J) i (rc w c) X) (Subsingleton.elim _ _)))
  B1 := by
    rintro a _ ρ ⟨m,n,l,rfl⟩ _
    exact (img_ball w c a m n l ρ).trans (congrArg (fun i => @Finset.image (RC d J) (RC d J) i (rc w c) _) (Subsingleton.elim _ _))
  B2 := by
    rintro a _ ρ' ⟨m,n,l,rfl⟩ u z hz
    have := u ((ball_rc w c a m n l ρ' z).2 hz)
    change (rc w c z : RC d J) ∈ (Finset.image (β:=RC d J) (rc w c) (Bl (d:=d) (J:=J) a₀ ρ)) at this
    obtain ⟨y,hy,e⟩ := Finset.mem_image.1 this
    exact (rc w c).injective e ▸ hy
  bary X s n := by
    have := bary_rc (w:=w) (c:=c) h₁ h₂ s n
    refine Eq.mp (congrArg (fun S => AR w c d (baryC X) (baryC S)) ?_) this
    exact congrArg (fun i => @Finset.image _ _ i (rc w c) X) (Subsingleton.elim _ _)
  M0 := MR.empty w c
  Mu G G' H H' a b := by
    have := MR.union a b
    convert this
  cc Q Q' q := ⟨q.1,q.2.cells.trans
    (congrArg (fun i => @Finset.image _ _ i (rc w c) _) (Subsingleton.elim _ _))⟩
  nT _ _ _ := rfl
  tr := by
    rintro a _ R ⟨m,n,l,rfl⟩ r₁ r₂ s k
    have r₃ := h₃.trans r₁
    obtain ⟨pr,t⟩ := FH.CT.Trial.transported r₃ ((by linarith : 200*R ≤ 200*R₂).trans h)
      ((by linarith : 200*R ≤ 200*R₂).trans h) (SY.translate (w.1+d*m,w.2+d*n) ((-(c.val:ℤ)+J*l:ℤ):ℝ)) a k
    rw [FH.CT.Tile.pm_list,FH.CT.Tile.pm_list]
    refine ⟨pr,t.mono ?_⟩
    intro q q' g i
    obtain ⟨tb,eq⟩ := g i
    obtain ⟨su,pd⟩ := trialC (d:=d) (J:=J) tb r₃
    exact ⟨⟨su.trans s,m,n,l,eq⟩,su,fun z hz => lt_of_lt_of_le (by linarith [tb.s1.1]) (pd z hz).2⟩
  adm Q Q' p p' q u := admits u.1 P g q.2 u.2
  wi Q Q' p p' y q u := (wiT_same q.2 u.1 P hor y).symm
  ker Q Q' X p p' G G' q _ _ u m hG F F' hF :=
    kernel ⟨u.1,q.2,m,hG,m.deep q.2 hG,cb_len Q⟩ P g fun γ γ' r => hF γ γ' ⟨r,m⟩
end FH.TT
#print axioms FH.TT.bary_rc
#print axioms FH.TT.iso
