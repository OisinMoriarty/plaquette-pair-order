/-
V84R_Pull. A coefficient of the actual jets depends only on the slopes and
readings of the probes in its own slots, not on the rest of the family nor
on the names of the probes. Both blocks and mixed blocks. So the families of
Q84_NeedA, chosen for each bin or pair of bins, are readings of ONE family.
No integrability or convergence is assumed.
-/
import FH.V84R_Phase

open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84R
open Classical Function FH.W13 FH.W13.Slot FH.C86Z FH.C

variable {α β : Type} {φ : α → β}

def ren (φ : α → β) (u : Slot α) : Slot β := fun i => (u i).map φ

theorem ren_supp (u : Slot α) : supp (ren φ u) = supp u := by
  ext i; simp [ren]
theorem ren_vacant {u : Slot α} : ren φ u = vacant ↔ u = vacant := by
  rw [← supp_eq_empty, ren_supp, supp_eq_empty]

/-- B is A read along φ -/
def Re (φ : α → β) (A : Jet β) (B : Jet α) : Prop := ∀ u, A (ren φ u) = B u

section
variable {A A' : Jet β} {B B' : Jet α}
theorem Re.base (z : ℂ) : Re φ (Jet.base z) (Jet.base z) := fun u => by
  simp only [Jet.base_cf, ren_vacant]
theorem Re.zero : Re φ (0 : Jet β) (0 : Jet α) := fun _ => rfl
theorem Re.one : Re φ (1 : Jet β) (1 : Jet α) := Re.base 1
theorem Re.add (a : Re φ A B) (b : Re φ A' B') : Re φ (A + A') (B + B') := fun u => congrArg₂ (· + ·) (a u) (b u)
theorem Re.neg (a : Re φ A B) : Re φ (-A) (-B) := fun u => congrArg Neg.neg (a u)
theorem Re.sub (a : Re φ A B) (b : Re φ A' B') : Re φ (A - A') (B - B') := fun u => congrArg₂ (· - ·) (a u) (b u)
theorem Re.sum {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Re φ (f j) (g j)) :
    Re φ (∑ j ∈ s, f j) (∑ j ∈ s, g j) := fun u => by
  simp only [Jet.sum_cf]
  exact Finset.sum_congr rfl fun j hj => h j hj u
theorem Re.tsum {ι : Type*} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j, Re φ (f j) (g j)) :
    Re φ (sumJ f) (sumJ g) := fun u => tsum_congr fun j => h j u
theorem Re.int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet β} {g : Ω → Jet α}
    (h : ∀ ω, Re φ (f ω) (g ω)) : Re φ (intJ μ f) (intJ μ g) := fun u =>
  integral_congr_ae (ae_of_all _ fun ω => h ω u)
end

variable [Fintype α] [Fintype β] {A A' : Jet β} {B B' : Jet α}

theorem Re.val (a : Re φ A B) : Jet.zeroProbe A = Jet.zeroProbe B := a vacant

theorem Re.mul (a : Re φ A B) (b : Re φ A' B') : Re φ (A * A') (B * B') := fun u => by
  rw [mul_splits, mul_splits, ren_supp]
  refine Finset.sum_congr rfl fun S _ => ?_
  have k : keep (ren φ u) S = ren φ (keep u S) := by
    funext i; by_cases hi : i ∈ S <;> simp [keep, ren, hi]
  have r : rest (ren φ u) S = ren φ (rest u S) := by
    funext i; by_cases hi : i ∈ S <;> simp [rest, ren, hi]
  rw [k, r, a, b]
theorem Re.prod {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Re φ (f j) (g j)) :
    Re φ (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => exact Re.one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Re.pow (a : Re φ A B) (n : ℕ) : Re φ (A ^ n) (B ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Re.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a
theorem Re.tail (a : Re φ A B) : Re φ (tailJ A) (tailJ B) := by
  unfold tailJ; rw [a.val]; exact a.sub (Re.base _)
theorem Re.exp (a : Re φ A B) : Re φ (expJ A) (expJ B) := by
  unfold expJ e4; rw [a.val]
  exact (Re.base _).mul (Re.sum fun n _ => (Re.base _).mul (a.tail.pow n))
theorem Re.inv (a : Re φ A B) : Re φ (invJ A) (invJ B) := by
  unfold invJ defect; rw [a.val]
  exact (Re.base _).mul (Re.sum fun n _ => (((Re.base _).mul a.tail).neg).pow n)
theorem Re.ratio (p : Prop) (a : Re φ A B) (b : Re φ A' B') : Re φ (ratioJ p A A') (ratioJ p B B') := by
  unfold ratioJ; split <;> [exact a.mul b.inv; exact Re.zero]
theorem Re.lin {f : β → ℂ} {g : α → ℂ} (h : ∀ a, f (φ a) = g a) :
    Re φ (linear f) (C86Z.linear g) := fun u => by
  by_cases hu : u = vacant
  · have h1 := zero_linear f
    have h2 := zero_linear g
    change linear f vacant = 0 at h1
    change C86Z.linear g vacant = 0 at h2
    rw [hu, ren_vacant.mpr rfl, h1, h2]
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
    rw [linear_leg g _ i (by simp) a, h]
    simp only [ren_vacant]

section recursion
variable {M : PM} {U : Pot M} {F : Fam M 0} {L L' : Label M 0} {n : ℕ}
  {W : InnerJ β M} {W' : InnerJ α M} {P : PotJ β U} {P' : PotJ α U} {K : LabelJ β L} {K' : LabelJ α L}
  {K₁ : LabelJ β L'} {K₁' : LabelJ α L'} {H : FamJ β F} {H' : FamJ α F}

def ReI (φ : α → β) (W : InnerJ β M) (W' : InnerJ α M) : Prop := ∀ Q ω, Re φ (W.wi Q ω) (W'.wi Q ω)
def ReP (φ : α → β) (P : PotJ β U) (P' : PotJ α U) : Prop := ∀ a ω G, Re φ (P.val a ω G) (P'.val a ω G)
def ReL (φ : α → β) (K : LabelJ β L) (K' : LabelJ α L) : Prop := ∀ ω G θ s, Re φ (K.val ω G θ s) (K'.val ω G θ s)
def ReF (φ : α → β) (H : FamJ β F) (H' : FamJ α F) : Prop := ∀ a, ReL φ (H.lab a) (H'.lab a)

theorem ReP.on (h : ReP φ P P') (X ω G) : Re φ (P.on X ω G) (P'.on X ω G) := Re.tsum fun a => by
  unfold PotJ.read; split <;> [exact Re.zero; exact h _ _ _]
theorem re_inside (hw : ReI φ W W') (hu : ReP φ P P') (Q G ω) : Re φ (insideJ W P Q G ω) (insideJ W' P' Q G ω) :=
  (hw Q ω).mul (hu.on _ _ _).exp
theorem re_trial (hw : ReI φ W W') (hu : ReP φ P P') (hk : ReL φ K K') (q : Tr M n) (i : Fin n) (ω G) :
    Re φ (trialJ W P K q i ω G) (trialJ W' P' K' q i ω G) :=
  Re.ratio _ (Re.int fun _ => Re.int fun _ => ((re_inside hw hu _ _ _).mul (hk _ _ _ _)).mul (Re.base _))
    (Re.int fun _ => re_inside hw hu _ _ _)
theorem re_exclude (L : Label M 0) (R : ℝ) (G : ML M) (h : Re φ A B) :
    Re φ (excludeJ L R G A) (excludeJ L R G B) := by
  unfold excludeJ; split <;> [exact Re.zero; exact h]
theorem re_correction (hw : ReI φ W W') (hu : ReP φ P P') (hk : ReL φ K K') (R ω G) :
    Re φ (correctionJ W P K R ω G) (correctionJ W' P' K' R ω G) :=
  re_exclude _ _ _ (Re.int fun _ => Re.sum fun _ _ => re_trial hw hu hk _ _ _ _)
theorem re_newPot (hw : ReI φ W W') (hu : ReP φ P P') (hf : ReF φ H H') (R b j) :
    ReP φ (newPotJ W P H R b j) (newPotJ W' P' H' R b j) :=
  fun a ω G => re_correction hw hu (hf a.1) R ω G
theorem re_res (hw : ReI φ W W') (hu : ReP φ P P') (hf : ReF φ H H') (R b j Q ω G) :
    Re φ (resJ W P H R b j Q ω G) (resJ W' P' H' R b j Q ω G) :=
  Re.one.sub (((re_newPot hw hu hf R b j).on _ _ _).neg).exp
theorem re_particle (hw : ReI φ W W') (hu : ReP φ P P') (hf : ReF φ H H') (R b c₀) (p : Particle F b) :
    ReL φ (particleJ W P H R b c₀ p) (particleJ W' P' H' R b c₀ p) := by
  cases p with
  | inl a => exact hf a
  | inr a => exact fun ω G _ _ => (re_correction hw hu (hf a.1) R ω G).neg
theorem re_choose (p : Prop) [d : Decidable p] (ha : ReL φ K K') (hb : ReL φ K₁ K₁') :
    ReL φ (chooseJ p K K₁) (chooseJ p K' K₁') := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb
theorem re_newFam (hw : ReI φ W W') (hu : ReP φ P P') (hf : ReF φ H H') (R b j c₀ ε) :
    ReF φ (newFamJ W P H R b j c₀ ε) (newFamJ W' P' H' R b j c₀ ε) := by
  rintro (c | a | ⟨k,a⟩)
  · exact fun ω G θ s => (Re.base _).mul (Re.prod fun i _ => re_particle hw hu hf R b c₀ _ _ _ _ _)
  · exact hf a.1
  · refine re_choose _ ?_ (re_choose _ ?_ ?_)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Re.base _)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Re.sum fun i _ => (Re.base _).mul (re_res hw hu hf R b j _ _ _))
    · exact fun ω G q s => re_exclude _ _ _ (Re.sum fun i _ =>
        (re_trial hw hu (hf a.1) _ _ _ _).mul (re_res hw hu hf R b j _ _ _)).neg
theorem re_stage (hw : ReI φ W W') (hf : ReF φ H H') (c : Cst) (R₀ : ℝ) (k : ℕ) :
    ReP φ (stageJ W c R₀ H k).pot (stageJ W' c R₀ H' k).pot ∧
      ReF φ (stageJ W c R₀ H k).fam (stageJ W' c R₀ H' k).fam := by
  induction k with
  | zero => exact ⟨fun a => Empty.elim a, hf⟩
  | succ k ih =>
    rw [stageJ, stageJ]
    refine ⟨?_, re_newFam hw ih.1 ih.2 _ _ _ _ _⟩
    rintro (a | a) ω G
    · exact ih.1 a ω G
    · exact re_newPot hw ih.1 ih.2 _ _ _ a ω G
end recursion

section torus
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C86Z.Physical FH.W13.Interface
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T E T' E' X : Type} [Fintype T] [Fintype E] [Fintype T'] [Fintype E'] [Fintype X]
  {c : Cst} {R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}
  {r' : Readout J T'} {ρ' : ℝ → Ac d → E' → ℂ} {τ' : ℝ → (Ysy b ε hor d).V → E' → ℂ}

/-- names of times and of event probes -/
def nm (a : T → T') (e : E → E') : Coord T X E → Coord T' X E' := Sum.map (Prod.map a id) e

/-- the family (r,ρ,τ) is part of (r',ρ',τ') under the names a, e -/
structure Sub (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (r' : Readout J T') (ρ' : ℝ → Ac d → E' → ℂ) (τ' : ℝ → (Ysy b ε hor d).V → E' → ℂ)
    (a : T → T') (e : E → E') : Prop where
  read : ∀ t f, r'.read (a t) f = r.read t f
  ord : ∀ s x i, ρ' s x (e i) = ρ s x i
  ver : ∀ s v i, τ' s v (e i) = τ s v i

theorem re_path {ι : Type} [Fintype ι] {a : T → T'} {e : E → E'} (w : ℂ) {f : T → X → ℂ} {f' : T' → X → ℂ}
    (y : ι → ℂ) {g : ι → E → ℂ} {g' : ι → E' → ℂ} (hf : ∀ t x, f' (a t) x = f t x)
    (hg : ∀ i j, g' i (e j) = g i j) : Re (nm a e) (pathJ w f' y g' 0) (pathJ w f y g 0) := by
  unfold pathJ C86Z.weight eventJ
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  refine (Re.base w).mul (((Re.base _).mul (Re.exp (Re.lin ?_))).mul
    (Re.prod fun i _ => (Re.base _).add (Re.lin ?_)))
  · rintro (⟨t,x⟩ | j)
    · exact hf t x
    · rfl
  · rintro (⟨t,x⟩ | j)
    · rfl
    · exact hg i j

variable {a : T → T'} {e : E → E'}

/-- **Naturality of the actual potential.** -/
theorem re_pot (h : Sub r ρ τ r' ρ' τ' a e) (N : ℕ) :
    ReP (nm a e) (potN b ε P hor d J c R₀ r' ρ' τ' N) (potN b ε P hor d J c R₀ r ρ τ N) := by
  refine (re_stage ?_ ?_ c R₀ N).1
  · intro Q γ
    refine re_path _ _ (fun t x => h.read _ _) fun i j => ?_
    unfold ordinary
    split
    · generalize γ.1.1.2.2 i = q
      cases q with
      | inl a => exact h.ord _ _ _
      | inr m => rfl
    · rfl
  · intro a γ G θ s
    exact re_path _ _ (fun t x => h.read _ _) fun i j => h.ver _ _ _

theorem re_W (h : Sub r ρ τ r' ρ' τ' a e) (N : ℕ) (γ : HB d J) :
    Re (nm a e) (V84Z.WJ b ε P hor d J c R₀ r' ρ' τ' N γ) (V84Z.WJ b ε P hor d J c R₀ r ρ τ N γ) := by
  refine ((Re.lin ?_).add (Re.sum fun i _ => ?_)).add ((re_pot h N).on _ _ _)
  · rintro (⟨t,x⟩ | j)
    · exact h.read _ _
    · rfl
  · have hl : Re (nm (X := Pl d) a e) (C86Z.linear (eventOnly (V84Z.slope d J ρ' γ i)))
        (C86Z.linear (eventOnly (V84Z.slope d J ρ γ i))) := by
      refine Re.lin ?_
      rintro (⟨t,x⟩ | j)
      · rfl
      · change V84Z.slope d J ρ' γ i (e j) = V84Z.slope d J ρ γ i j
        unfold V84Z.slope
        generalize γ.1.1.2.2 i = q
        cases q with
        | inl a => exact h.ord _ _ _
        | inr m => rfl
    exact ((hl.sub ((Re.base _).mul (hl.pow 2))).add ((Re.base _).mul (hl.pow 3))).sub
      ((Re.base _).mul (hl.pow 4))

/-- **Naturality of `effJ`.** -/
theorem re_eff (h : Sub r ρ τ r' ρ' τ' a e) (N : ℕ) :
    Re (nm a e) (effJ b ε P hor d J c R₀ r' ρ' τ' N) (effJ b ε P hor d J c R₀ r ρ τ N) := by
  rw [V84Z.effJ_exp, V84Z.effJ_exp]
  exact Re.int fun γ => (re_W h N γ).exp
end torus

/-- A contraction which sees only the named probes may be done in the small family. -/
theorem con_re {A : Jet β} {B : Jet α} (h : Re φ A B) (hφ : Injective φ) (p : Fin 4 → α → ℂ)
    (q : Fin 4 → β → ℂ) (o : Fin 4 → ℂ) (h1 : ∀ i a, q i (φ a) = p i a)
    (h0 : ∀ i b, b ∉ Set.range φ → q i b = 0) : V84Z.con q o A = V84Z.con p o B := by
  rw [V84Z.con_eq, V84Z.con_eq]
  have hr : Injective (ren φ) := fun u v e => funext fun i =>
    Option.map_injective hφ (congrFun e i)
  symm
  refine Finset.sum_of_injOn (ren φ) hr.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro v _ hv
    by_contra hc
    refine hv ?_
    have hne := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hc)
    have ex : ∀ i, ∃ a, (a : Option α).map φ = v i := by
      intro i
      rcases hvi : v i with _ | b
      · exact ⟨none, rfl⟩
      · by_cases hb : b ∈ Set.range φ
        · obtain ⟨a, rfl⟩ := hb; exact ⟨some a, rfl⟩
        · exact (hne i (Finset.mem_univ i) (by rw [hvi]; exact h0 i b hb)).elim
    choose u hu using ex
    exact ⟨u, by simp, funext hu⟩
  · intro u _
    rw [h u]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold ren
    cases u i with
    | none => rfl
    | some a => exact (h1 i a).symm
end FH.V84R
#print axioms FH.V84R.re_stage
#print axioms FH.V84R.re_pot
#print axioms FH.V84R.re_eff
#print axioms FH.V84R.con_re
