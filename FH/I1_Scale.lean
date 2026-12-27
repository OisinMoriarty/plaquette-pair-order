/-
I1_Scale. Homogeneity of the actual jets in the density readouts: if the
readout a t of one family is z t times the readout t of another, then every
coefficient is the product of the numbers z of its density slots times the
coefficient of the other family. No integrability is used. Same induction as
FH/V84S_Swap.lean (case z = 1).
-/
import FH.V84S_Swap

open MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I1
open Classical Function FH.W13 FH.W13.Slot FH.C86Z FH.C
open FH.V84R (nm)

variable {α β : Type} {φ : α → β} {k : α → ℂ}

def one1 (k : α → ℂ) : Option α → ℂ
  | none => 1
  | some a => k a
/-- the product of the weights of the occupied slots -/
def wt (k : α → ℂ) (u : Slot α) : ℂ := ∏ i, one1 k (u i)
def ren (φ : α → β) (u : Slot α) : Slot β := fun i => (u i).map φ

theorem ren_supp {u : Slot α} : supp (ren φ u) = supp u := by ext i; simp [ren]
theorem ren_vacant {u : Slot α} : ren φ u = vacant ↔ u = vacant := by
  constructor
  · intro h; funext i; have := congrFun h i; simpa [ren, vacant] using this
  · rintro rfl; rfl
theorem wt_vacant : wt k (vacant : Slot α) = 1 := by simp [wt, vacant, one1]
theorem wt_update (u : Slot α) (i : Fin 4) (hi : u i = none) (a : α) : wt k (update u i (some a)) = k a * wt k u := by
  unfold wt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun j => one1 k (u j)) (Finset.mem_univ i), hi]
  simp only [update_self, one1, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
theorem wt_split (u : Slot α) (S : Finset (Fin 4)) : wt k u = wt k (keep u S) * wt k (rest u S) := by
  unfold wt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ S <;> simp [keep, rest, h, one1]

/-- A read along φ is B with weights -/
def Rs (φ : α → β) (k : α → ℂ) (A : Jet β) (B : Jet α) : Prop := ∀ u, A (ren φ u) = wt k u * B u

section
variable {A A' : Jet β} {B B' : Jet α}
theorem Rs.base (z : ℂ) : Rs φ k (Jet.base z) (Jet.base z) := fun u => by
  simp only [Jet.base_cf, ren_vacant]
  by_cases h : u = vacant
  · rw [h, wt_vacant]; simp
  · simp [h]
theorem Rs.zero : Rs φ k (0 : Jet β) (0 : Jet α) := fun _ => (mul_zero _).symm
theorem Rs.one : Rs φ k (1 : Jet β) (1 : Jet α) := Rs.base 1
theorem Rs.add (a : Rs φ k A B) (b : Rs φ k A' B') : Rs φ k (A + A') (B + B') := fun u =>
  (congrArg₂ (· + ·) (a u) (b u)).trans (mul_add _ _ _).symm
theorem Rs.neg (a : Rs φ k A B) : Rs φ k (-A) (-B) := fun u => (congrArg Neg.neg (a u)).trans (mul_neg _ _).symm
theorem Rs.sub (a : Rs φ k A B) (b : Rs φ k A' B') : Rs φ k (A - A') (B - B') := fun u =>
  (congrArg₂ (· - ·) (a u) (b u)).trans (mul_sub _ _ _).symm
theorem Rs.sum {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Rs φ k (f j) (g j)) :
    Rs φ k (∑ j ∈ s, f j) (∑ j ∈ s, g j) := fun u => by
  simp only [Jet.sum_cf, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj u
theorem Rs.tsum {ι : Type*} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j, Rs φ k (f j) (g j)) :
    Rs φ k (sumJ f) (sumJ g) := fun u => (tsum_congr fun j => h j u).trans tsum_mul_left
theorem Rs.int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet β} {g : Ω → Jet α}
    (h : ∀ ω, Rs φ k (f ω) (g ω)) : Rs φ k (intJ μ f) (intJ μ g) := fun u =>
  (integral_congr_ae (ae_of_all _ fun ω => h ω u)).trans (integral_const_mul _ _)
end

variable [Fintype α] [Fintype β] {A A' : Jet β} {B B' : Jet α}

theorem Rs.val (a : Rs φ k A B) : Jet.zeroProbe A = Jet.zeroProbe B := (a vacant).trans (by rw [wt_vacant, one_mul]; rfl)

theorem Rs.mul (a : Rs φ k A B) (b : Rs φ k A' B') : Rs φ k (A * A') (B * B') := fun u => by
  rw [mul_splits, mul_splits, ren_supp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  have h1 : keep (ren φ u) S = ren φ (keep u S) := by
    funext i; unfold keep ren; beta_reduce; split_ifs <;> rfl
  have h2 : rest (ren φ u) S = ren φ (rest u S) := by
    funext i; unfold rest ren; beta_reduce; split_ifs <;> rfl
  rw [h1, h2, a, b, wt_split u S]
  ring
theorem Rs.prod {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Rs φ k (f j) (g j)) :
    Rs φ k (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => exact Rs.one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Rs.pow (a : Rs φ k A B) (n : ℕ) : Rs φ k (A ^ n) (B ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Rs.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a
theorem Rs.tail (a : Rs φ k A B) : Rs φ k (tailJ A) (tailJ B) := by
  unfold tailJ; rw [a.val]; exact a.sub (Rs.base _)
theorem Rs.exp (a : Rs φ k A B) : Rs φ k (expJ A) (expJ B) := by
  unfold expJ e4; rw [a.val]
  exact (Rs.base _).mul (Rs.sum fun n _ => (Rs.base _).mul (a.tail.pow n))
theorem Rs.inv (a : Rs φ k A B) : Rs φ k (invJ A) (invJ B) := by
  unfold invJ defect; rw [a.val]
  exact (Rs.base _).mul (Rs.sum fun n _ => (((Rs.base _).mul a.tail).neg).pow n)
theorem Rs.ratio (p : Prop) (a : Rs φ k A B) (b : Rs φ k A' B') : Rs φ k (ratioJ p A A') (ratioJ p B B') := by
  unfold ratioJ; split <;> [exact a.mul b.inv; exact Rs.zero]
theorem Rs.lin {f : β → ℂ} {g : α → ℂ} (h : ∀ a, f (φ a) = k a * g a) : Rs φ k (linear f) (C86Z.linear g) := fun u => by
  by_cases hu : u = vacant
  · have h1 := zero_linear f
    have h2 := zero_linear g
    change linear f vacant = 0 at h1
    change C86Z.linear g vacant = 0 at h2
    rw [hu, ren_vacant.mpr rfl, h1, h2, mul_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
    have e : u = update (update u i none) i (some a) := by simp [← ha]
    have e' : ren φ u = update (ren φ (update u i none)) i (some (φ a)) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [ren, ha]
      · simp [ren, hj]
    rw [e', linear_leg f _ i (by simp [ren]) (φ a)]
    conv_rhs => rw [e]
    rw [linear_leg g _ i (by simp) a, wt_update _ i (by simp) a, h]
    simp only [ren_vacant]
    by_cases hv : update u i none = vacant
    · rw [if_pos hv, if_pos hv, hv, wt_vacant, mul_one]
    · rw [if_neg hv, if_neg hv, mul_zero]

section recursion
variable {M : PM} {U : Pot M} {F : Fam M 0} {L L' : Label M 0} {n : ℕ}
  {W : InnerJ β M} {W' : InnerJ α M} {P : PotJ β U} {P' : PotJ α U} {K : LabelJ β L} {K' : LabelJ α L}
  {K₁ : LabelJ β L'} {K₁' : LabelJ α L'} {H : FamJ β F} {H' : FamJ α F}

def RsI (φ : α → β) (k : α → ℂ) (W : InnerJ β M) (W' : InnerJ α M) : Prop := ∀ Q ω, Rs φ k (W.wi Q ω) (W'.wi Q ω)
def RsP (φ : α → β) (k : α → ℂ) (P : PotJ β U) (P' : PotJ α U) : Prop := ∀ a ω G, Rs φ k (P.val a ω G) (P'.val a ω G)
def RsL (φ : α → β) (k : α → ℂ) (K : LabelJ β L) (K' : LabelJ α L) : Prop := ∀ ω G θ s, Rs φ k (K.val ω G θ s) (K'.val ω G θ s)
def RsF (φ : α → β) (k : α → ℂ) (H : FamJ β F) (H' : FamJ α F) : Prop := ∀ a, RsL φ k (H.lab a) (H'.lab a)

theorem RsP.on (h : RsP φ k P P') (X ω G) : Rs φ k (P.on X ω G) (P'.on X ω G) := Rs.tsum fun a => by
  unfold PotJ.read; split <;> [exact Rs.zero; exact h _ _ _]
theorem rs_inside (hw : RsI φ k W W') (hu : RsP φ k P P') (Q G ω) : Rs φ k (insideJ W P Q G ω) (insideJ W' P' Q G ω) :=
  (hw Q ω).mul (hu.on _ _ _).exp
theorem rs_trial (hw : RsI φ k W W') (hu : RsP φ k P P') (hk : RsL φ k K K') (q : Tr M n) (i : Fin n) (ω G) :
    Rs φ k (trialJ W P K q i ω G) (trialJ W' P' K' q i ω G) :=
  Rs.ratio _ (Rs.int fun _ => Rs.int fun _ => ((rs_inside hw hu _ _ _).mul (hk _ _ _ _)).mul (Rs.base _))
    (Rs.int fun _ => rs_inside hw hu _ _ _)
theorem rs_exclude (L : Label M 0) (R : ℝ) (G : ML M) (h : Rs φ k A B) :
    Rs φ k (excludeJ L R G A) (excludeJ L R G B) := by
  unfold excludeJ; split <;> [exact Rs.zero; exact h]
theorem rs_correction (hw : RsI φ k W W') (hu : RsP φ k P P') (hk : RsL φ k K K') (R ω G) :
    Rs φ k (correctionJ W P K R ω G) (correctionJ W' P' K' R ω G) :=
  rs_exclude _ _ _ (Rs.int fun _ => Rs.sum fun _ _ => rs_trial hw hu hk _ _ _ _)
theorem rs_newPot (hw : RsI φ k W W') (hu : RsP φ k P P') (hf : RsF φ k H H') (R b j) :
    RsP φ k (newPotJ W P H R b j) (newPotJ W' P' H' R b j) :=
  fun a ω G => rs_correction hw hu (hf a.1) R ω G
theorem rs_res (hw : RsI φ k W W') (hu : RsP φ k P P') (hf : RsF φ k H H') (R b j Q ω G) :
    Rs φ k (resJ W P H R b j Q ω G) (resJ W' P' H' R b j Q ω G) :=
  Rs.one.sub (((rs_newPot hw hu hf R b j).on _ _ _).neg).exp
theorem rs_particle (hw : RsI φ k W W') (hu : RsP φ k P P') (hf : RsF φ k H H') (R b c₀) (p : Particle F b) :
    RsL φ k (particleJ W P H R b c₀ p) (particleJ W' P' H' R b c₀ p) := by
  cases p with
  | inl a => exact hf a
  | inr a => exact fun ω G _ _ => (rs_correction hw hu (hf a.1) R ω G).neg
theorem rs_choose (p : Prop) [d : Decidable p] (ha : RsL φ k K K') (hb : RsL φ k K₁ K₁') :
    RsL φ k (chooseJ p K K₁) (chooseJ p K' K₁') := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb
theorem rs_newFam (hw : RsI φ k W W') (hu : RsP φ k P P') (hf : RsF φ k H H') (R b j c₀ ε) :
    RsF φ k (newFamJ W P H R b j c₀ ε) (newFamJ W' P' H' R b j c₀ ε) := by
  rintro (c | a | ⟨kk,a⟩)
  · exact fun ω G θ s => (Rs.base _).mul (Rs.prod fun i _ => rs_particle hw hu hf R b c₀ _ _ _ _ _)
  · exact hf a.1
  · refine rs_choose _ ?_ (rs_choose _ ?_ ?_)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Rs.base _)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Rs.sum fun i _ => (Rs.base _).mul (rs_res hw hu hf R b j _ _ _))
    · exact fun ω G q s => rs_exclude _ _ _ (Rs.sum fun i _ =>
        (rs_trial hw hu (hf a.1) _ _ _ _).mul (rs_res hw hu hf R b j _ _ _)).neg
theorem rs_stage (hw : RsI φ k W W') (hf : RsF φ k H H') (c : Cst) (R₀ : ℝ) (kk : ℕ) :
    RsP φ k (stageJ W c R₀ H kk).pot (stageJ W' c R₀ H' kk).pot ∧
      RsF φ k (stageJ W c R₀ H kk).fam (stageJ W' c R₀ H' kk).fam := by
  induction kk with
  | zero => exact ⟨fun a => Empty.elim a, hf⟩
  | succ kk ih =>
    rw [stageJ, stageJ]
    refine ⟨?_, rs_newFam hw ih.1 ih.2 _ _ _ _ _⟩
    rintro (a | a) ω G
    · exact ih.1 a ω G
    · exact rs_newPot hw ih.1 ih.2 _ _ _ a ω G
end recursion

section torus
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C86Z.Physical FH.W13.Interface
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E T' E' X : Type} [Fintype T] [Fintype E] [Fintype T'] [Fintype E'] [Fintype X]
  {c : Cst} {R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {r' : Readout J T'} {ρ' : ℝ → Ac d → E' → ℂ} {τ' : ℝ → (Ysy b ε hor d).V → E' → ℂ}

/-- weights on the density coordinates only -/
def dw {T X E : Type} (z : T → ℂ) : Coord T X E → ℂ
  | .inl (t,_) => z t
  | .inr _ => 1

theorem rs_path {ι : Type} [Fintype ι] {a : T → T'} {e : E → E'} {z : T → ℂ} (w : ℂ) {f : T → X → ℂ} {f' : T' → X → ℂ}
    (y : ι → ℂ) {g : ι → E → ℂ} {g' : ι → E' → ℂ} (hf : ∀ t x, f' (a t) x = z t * f t x)
    (hg : ∀ i j, g' i (e j) = g i j) : Rs (nm a e) (dw z) (pathJ w f' y g' 0) (pathJ w f y g 0) := by
  unfold pathJ C86Z.weight eventJ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine (Rs.base w).mul (((Rs.base _).mul (Rs.exp (Rs.lin ?_))).mul
    (Rs.prod fun i _ => (Rs.base _).add (Rs.lin ?_)))
  · rintro (⟨t,x⟩ | j)
    · exact hf t x
    · exact (mul_zero _).symm
  · rintro (⟨t,x⟩ | j)
    · exact (mul_zero _).symm
    · exact (hg i j).trans (one_mul _).symm

variable {a : T → T'} {e : E → E'} {z : T → ℂ}

/-- (r,ρ,τ) is part of (r',ρ',τ') up to the factors z of the readouts -/
structure SubW (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (r' : Readout J T') (ρ' : ℝ → Ac d → E' → ℂ) (τ' : ℝ → (Ysy b ε hor d).V → E' → ℂ)
    (a : T → T') (e : E → E') (z : T → ℂ) : Prop where
  read : ∀ t f, r'.read (a t) f = z t * r.read t f
  ord : ∀ s x i, ρ' s x (e i) = ρ s x i
  ver : ∀ s v i, τ' s v (e i) = τ s v i

/-- **Homogeneity of the actual potential.** -/
theorem rs_pot (h : SubW r ρ τ r' ρ' τ' a e z) (N : ℕ) :
    RsP (nm a e) (dw z) (potN b ε P hor d J c R₀ r' ρ' τ' N) (potN b ε P hor d J c R₀ r ρ τ N) := by
  refine (rs_stage ?_ ?_ c R₀ N).1
  · intro Q γ
    refine rs_path _ _ (fun t x => h.read _ _) fun i j => ?_
    unfold ordinary
    split
    · generalize γ.1.1.2.2 i = q
      cases q with
      | inl a => exact h.ord _ _ _
      | inr m => rfl
    · rfl
  · intro a γ G θ s
    exact rs_path _ _ (fun t x => h.read _ _) fun i j => h.ver _ _ _
end torus
end FH.I1
#print axioms FH.I1.rs_pot
