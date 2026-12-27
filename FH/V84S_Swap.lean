/-
V84S_Swap. As V84R_Pull, with a permutation of the four slots added: a
coefficient of the actual jets depends only on the probes in its slots, not
on the names of the probes nor on the numbers of the slots. Hence the two
pair factors of (H22) are readings of ONE random variable per bond and bin.
-/
import FH.V84R_Pull

open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84S.Sw
open Classical Function FH.W13 FH.W13.Slot FH.C86Z FH.C
open FH.V84R (nm Sub)

variable {α β : Type} {φ : α → β} {π : Equiv.Perm (Fin 4)}

def ren (π : Equiv.Perm (Fin 4)) (φ : α → β) (u : Slot α) : Slot β := fun i => (u (π i)).map φ

theorem ren_supp {u : Slot α} {i : Fin 4} : i ∈ supp (ren π φ u) ↔ π i ∈ supp u := by simp [ren]
theorem ren_vacant {u : Slot α} : ren π φ u = vacant ↔ u = vacant := by
  constructor
  · intro h
    funext i
    have := congrFun h (π.symm i)
    simpa [ren, vacant] using this
  · rintro rfl; rfl

/-- B is A read along π and φ -/
def Re (π : Equiv.Perm (Fin 4)) (φ : α → β) (A : Jet β) (B : Jet α) : Prop := ∀ u, A (ren π φ u) = B u

section
variable {A A' : Jet β} {B B' : Jet α}
theorem Re.base (z : ℂ) : Re π φ (Jet.base z) (Jet.base z) := fun u => by
  simp only [Jet.base_cf, ren_vacant]
theorem Re.zero : Re π φ (0 : Jet β) (0 : Jet α) := fun _ => rfl
theorem Re.one : Re π φ (1 : Jet β) (1 : Jet α) := Re.base 1
theorem Re.add (a : Re π φ A B) (b : Re π φ A' B') : Re π φ (A + A') (B + B') := fun u => congrArg₂ (· + ·) (a u) (b u)
theorem Re.neg (a : Re π φ A B) : Re π φ (-A) (-B) := fun u => congrArg Neg.neg (a u)
theorem Re.sub (a : Re π φ A B) (b : Re π φ A' B') : Re π φ (A - A') (B - B') := fun u => congrArg₂ (· - ·) (a u) (b u)
theorem Re.sum {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Re π φ (f j) (g j)) :
    Re π φ (∑ j ∈ s, f j) (∑ j ∈ s, g j) := fun u => by
  simp only [Jet.sum_cf]
  exact Finset.sum_congr rfl fun j hj => h j hj u
theorem Re.tsum {ι : Type*} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j, Re π φ (f j) (g j)) :
    Re π φ (sumJ f) (sumJ g) := fun u => tsum_congr fun j => h j u
theorem Re.int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet β} {g : Ω → Jet α}
    (h : ∀ ω, Re π φ (f ω) (g ω)) : Re π φ (intJ μ f) (intJ μ g) := fun u =>
  integral_congr_ae (ae_of_all _ fun ω => h ω u)
end

variable [Fintype α] [Fintype β] {A A' : Jet β} {B B' : Jet α}

theorem Re.val (a : Re π φ A B) : Jet.zeroProbe A = Jet.zeroProbe B := a vacant

theorem Re.mul (a : Re π φ A B) (b : Re π φ A' B') : Re π φ (A * A') (B * B') := fun u => by
  rw [mul_splits, mul_splits]
  refine Finset.sum_nbij' (fun S => S.map π.toEmbedding) (fun S => S.map π.symm.toEmbedding) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact ren_supp.mp (hS hj)
  · intro S hS
    rw [Finset.mem_powerset] at hS ⊢
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
    exact ren_supp.mpr (by simpa using hS hj)
  · intro S _; ext i; simp
  · intro S _; ext i; simp
  · intro S _
    have m (i) : π i ∈ S.map π.toEmbedding ↔ i ∈ S := by simp
    have k : keep (ren π φ u) S = ren π φ (keep u (S.map π.toEmbedding)) := by
      funext i
      unfold keep ren; beta_reduce
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos ((m i).mpr hi)]
      · rw [if_neg hi, if_neg fun h => hi ((m i).mp h)]; rfl
    have r : rest (ren π φ u) S = ren π φ (rest u (S.map π.toEmbedding)) := by
      funext i
      unfold rest ren; beta_reduce
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos ((m i).mpr hi)]; rfl
      · rw [if_neg hi, if_neg fun h => hi ((m i).mp h)]
    rw [k, r, a, b]
theorem Re.prod {ι : Type*} {s : Finset ι} {f : ι → Jet β} {g : ι → Jet α} (h : ∀ j ∈ s, Re π φ (f j) (g j)) :
    Re π φ (∏ j ∈ s, f j) (∏ j ∈ s, g j) := by
  induction s using Finset.induction_on with
  | empty => exact Re.one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Re.pow (a : Re π φ A B) (n : ℕ) : Re π φ (A ^ n) (B ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact Re.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a
theorem Re.tail (a : Re π φ A B) : Re π φ (tailJ A) (tailJ B) := by
  unfold tailJ; rw [a.val]; exact a.sub (Re.base _)
theorem Re.exp (a : Re π φ A B) : Re π φ (expJ A) (expJ B) := by
  unfold expJ e4; rw [a.val]
  exact (Re.base _).mul (Re.sum fun n _ => (Re.base _).mul (a.tail.pow n))
theorem Re.inv (a : Re π φ A B) : Re π φ (invJ A) (invJ B) := by
  unfold invJ defect; rw [a.val]
  exact (Re.base _).mul (Re.sum fun n _ => (((Re.base _).mul a.tail).neg).pow n)
theorem Re.ratio (p : Prop) (a : Re π φ A B) (b : Re π φ A' B') : Re π φ (ratioJ p A A') (ratioJ p B B') := by
  unfold ratioJ; split <;> [exact a.mul b.inv; exact Re.zero]
theorem Re.lin {f : β → ℂ} {g : α → ℂ} (h : ∀ a, f (φ a) = g a) :
    Re π φ (linear f) (C86Z.linear g) := fun u => by
  by_cases hu : u = vacant
  · have h1 := zero_linear f
    have h2 := zero_linear g
    change linear f vacant = 0 at h1
    change C86Z.linear g vacant = 0 at h2
    rw [hu, ren_vacant.mpr rfl, h1, h2]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
    have e : u = update (update u i none) i (some a) := by simp [← ha]
    have e' : ren π φ u = update (ren π φ (update u i none)) (π.symm i) (some (φ a)) := by
      funext j
      by_cases hj : j = π.symm i
      · subst hj; simp [ren, ha]
      · have hj' : π j ≠ i := fun h => hj (by rw [← h]; simp)
        simp [ren, hj, hj']
    rw [e', linear_leg f _ (π.symm i) (by unfold ren; rw [Equiv.apply_symm_apply, update_self]; rfl) (φ a)]
    conv_rhs => rw [e]
    rw [linear_leg g _ i (by simp) a, h]
    simp only [ren_vacant]

section recursion
variable {M : PM} {U : Pot M} {F : Fam M 0} {L L' : Label M 0} {n : ℕ}
  {W : InnerJ β M} {W' : InnerJ α M} {P : PotJ β U} {P' : PotJ α U} {K : LabelJ β L} {K' : LabelJ α L}
  {K₁ : LabelJ β L'} {K₁' : LabelJ α L'} {H : FamJ β F} {H' : FamJ α F}

def ReI (π : Equiv.Perm (Fin 4)) (φ : α → β) (W : InnerJ β M) (W' : InnerJ α M) : Prop := ∀ Q ω, Re π φ (W.wi Q ω) (W'.wi Q ω)
def ReP (π : Equiv.Perm (Fin 4)) (φ : α → β) (P : PotJ β U) (P' : PotJ α U) : Prop := ∀ a ω G, Re π φ (P.val a ω G) (P'.val a ω G)
def ReL (π : Equiv.Perm (Fin 4)) (φ : α → β) (K : LabelJ β L) (K' : LabelJ α L) : Prop := ∀ ω G θ s, Re π φ (K.val ω G θ s) (K'.val ω G θ s)
def ReF (π : Equiv.Perm (Fin 4)) (φ : α → β) (H : FamJ β F) (H' : FamJ α F) : Prop := ∀ a, ReL π φ (H.lab a) (H'.lab a)

theorem ReP.on (h : ReP π φ P P') (X ω G) : Re π φ (P.on X ω G) (P'.on X ω G) := Re.tsum fun a => by
  unfold PotJ.read; split <;> [exact Re.zero; exact h _ _ _]
theorem re_inside (hw : ReI π φ W W') (hu : ReP π φ P P') (Q G ω) : Re π φ (insideJ W P Q G ω) (insideJ W' P' Q G ω) :=
  (hw Q ω).mul (hu.on _ _ _).exp
theorem re_trial (hw : ReI π φ W W') (hu : ReP π φ P P') (hk : ReL π φ K K') (q : Tr M n) (i : Fin n) (ω G) :
    Re π φ (trialJ W P K q i ω G) (trialJ W' P' K' q i ω G) :=
  Re.ratio _ (Re.int fun _ => Re.int fun _ => ((re_inside hw hu _ _ _).mul (hk _ _ _ _)).mul (Re.base _))
    (Re.int fun _ => re_inside hw hu _ _ _)
theorem re_exclude (L : Label M 0) (R : ℝ) (G : ML M) (h : Re π φ A B) :
    Re π φ (excludeJ L R G A) (excludeJ L R G B) := by
  unfold excludeJ; split <;> [exact Re.zero; exact h]
theorem re_correction (hw : ReI π φ W W') (hu : ReP π φ P P') (hk : ReL π φ K K') (R ω G) :
    Re π φ (correctionJ W P K R ω G) (correctionJ W' P' K' R ω G) :=
  re_exclude _ _ _ (Re.int fun _ => Re.sum fun _ _ => re_trial hw hu hk _ _ _ _)
theorem re_newPot (hw : ReI π φ W W') (hu : ReP π φ P P') (hf : ReF π φ H H') (R b j) :
    ReP π φ (newPotJ W P H R b j) (newPotJ W' P' H' R b j) :=
  fun a ω G => re_correction hw hu (hf a.1) R ω G
theorem re_res (hw : ReI π φ W W') (hu : ReP π φ P P') (hf : ReF π φ H H') (R b j Q ω G) :
    Re π φ (resJ W P H R b j Q ω G) (resJ W' P' H' R b j Q ω G) :=
  Re.one.sub (((re_newPot hw hu hf R b j).on _ _ _).neg).exp
theorem re_particle (hw : ReI π φ W W') (hu : ReP π φ P P') (hf : ReF π φ H H') (R b c₀) (p : Particle F b) :
    ReL π φ (particleJ W P H R b c₀ p) (particleJ W' P' H' R b c₀ p) := by
  cases p with
  | inl a => exact hf a
  | inr a => exact fun ω G _ _ => (re_correction hw hu (hf a.1) R ω G).neg
theorem re_choose (p : Prop) [d : Decidable p] (ha : ReL π φ K K') (hb : ReL π φ K₁ K₁') :
    ReL π φ (chooseJ p K K₁) (chooseJ p K' K₁') := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb
theorem re_newFam (hw : ReI π φ W W') (hu : ReP π φ P P') (hf : ReF π φ H H') (R b j c₀ ε) :
    ReF π φ (newFamJ W P H R b j c₀ ε) (newFamJ W' P' H' R b j c₀ ε) := by
  rintro (c | a | ⟨k,a⟩)
  · exact fun ω G θ s => (Re.base _).mul (Re.prod fun i _ => re_particle hw hu hf R b c₀ _ _ _ _ _)
  · exact hf a.1
  · refine re_choose _ ?_ (re_choose _ ?_ ?_)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Re.base _)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Re.sum fun i _ => (Re.base _).mul (re_res hw hu hf R b j _ _ _))
    · exact fun ω G q s => re_exclude _ _ _ (Re.sum fun i _ =>
        (re_trial hw hu (hf a.1) _ _ _ _).mul (re_res hw hu hf R b j _ _ _)).neg
theorem re_stage (hw : ReI π φ W W') (hf : ReF π φ H H') (c : Cst) (R₀ : ℝ) (k : ℕ) :
    ReP π φ (stageJ W c R₀ H k).pot (stageJ W' c R₀ H' k).pot ∧
      ReF π φ (stageJ W c R₀ H k).fam (stageJ W' c R₀ H' k).fam := by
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

theorem re_path {ι : Type} [Fintype ι] {a : T → T'} {e : E → E'} (w : ℂ) {f : T → X → ℂ} {f' : T' → X → ℂ}
    (y : ι → ℂ) {g : ι → E → ℂ} {g' : ι → E' → ℂ} (hf : ∀ t x, f' (a t) x = f t x)
    (hg : ∀ i j, g' i (e j) = g i j) : Re π (nm a e) (pathJ w f' y g' 0) (pathJ w f y g 0) := by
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
    ReP π (nm a e) (potN b ε P hor d J c R₀ r' ρ' τ' N) (potN b ε P hor d J c R₀ r ρ τ N) := by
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
    Re π (nm a e) (V84Z.WJ b ε P hor d J c R₀ r' ρ' τ' N γ) (V84Z.WJ b ε P hor d J c R₀ r ρ τ N γ) := by
  refine ((Re.lin ?_).add (Re.sum fun i _ => ?_)).add ((re_pot h N).on _ _ _)
  · rintro (⟨t,x⟩ | j)
    · exact h.read _ _
    · rfl
  · have hl : Re π (nm (X := Pl d) a e) (C86Z.linear (eventOnly (V84Z.slope d J ρ' γ i)))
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

end torus

/-! ## blocks and pair factors -/
theorem pull [Fintype α] [Fintype β] (hφ : Injective φ) {p F : α → ℂ} {q G : β → ℂ} (h1 : ∀ a, q (φ a) = p a)
    (h0 : ∀ b, b ∉ Set.range φ → q b = 0) (h : ∀ a, G (φ a) = F a) : ∑ b, q b * G b = ∑ a, p a * F a := by
  symm
  refine Finset.sum_of_injOn φ hφ.injOn (fun _ _ => Finset.mem_univ _) ?_ fun a _ => by rw [h1, h]
  intro b _ hb
  rw [h0 b fun ⟨a, e⟩ => hb ⟨a, by simp, e⟩, zero_mul]

theorem blk_one [Fintype α] (p : Fin 4 → α → ℂ) (i : Fin 4) (X : Jet α) :
    V84Z.blk p X {i} = ∑ a, p i a * X (update vacant i (some a)) := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({i} : Finset (Fin 4))) = [i] by revert i; decide]
  rfl

theorem blk_two [Fintype α] (p : Fin 4 → α → ℂ) {i j : Fin 4} (hij : i < j) (X : Jet α) :
    V84Z.blk p X {i,j} = ∑ a, p i a * ∑ b, p j b * X (update (update vacant i (some a)) j (some b)) := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({i,j} : Finset (Fin 4))) = [i,j] by revert i j; decide]
  change probe (p i) i (probe (p j) j X) vacant = _
  have h1 : (vacant : Slot α) i = none := rfl
  unfold probe
  rw [if_pos h1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [hij.ne', vacant])]

section
variable [Fintype α] [Fintype β] {A : Jet β} {B : Jet α} {p : Fin 4 → α → ℂ} {q : Fin 4 → β → ℂ}
theorem Re.blk1 (h : Re π φ A B) (hφ : Injective φ) {i i' : Fin 4} (hi : π i = i')
    (h1 : ∀ a, q i (φ a) = p i' a) (h0 : ∀ b, b ∉ Set.range φ → q i b = 0) :
    V84Z.blk q A {i} = V84Z.blk p B {i'} := by
  rw [blk_one, blk_one]
  refine pull hφ h1 h0 fun a => ?_
  rw [← h]
  congr 1
  funext k
  subst hi
  by_cases hk : k = i
  · subst hk; simp [ren]
  · simp [ren, hk, vacant]
theorem Re.blk2 (h : Re π φ A B) (hφ : Injective φ) {i i' j j' : Fin 4} (hij : i < j) (hij' : i' < j')
    (hi : π i = i') (hj : π j = j')
    (h1 : ∀ a, q i (φ a) = p i' a) (h0 : ∀ b, b ∉ Set.range φ → q i b = 0)
    (g1 : ∀ a, q j (φ a) = p j' a) (g0 : ∀ b, b ∉ Set.range φ → q j b = 0) :
    V84Z.blk q A {i,j} = V84Z.blk p B {i',j'} := by
  rw [blk_two _ hij, blk_two _ hij']
  refine pull hφ h1 h0 fun a => pull hφ g1 g0 fun b => ?_
  rw [← h]
  congr 1
  funext k
  subst hi hj
  by_cases hk : k = j
  · subst hk; simp [ren]
  · by_cases hk' : k = i
    · subst hk'; simp [ren, hk]
    · simp [ren, hk, hk', vacant]
end
end FH.V84S.Sw
#print axioms FH.V84S.Sw.re_pot
#print axioms FH.V84S.Sw.Re.blk2
