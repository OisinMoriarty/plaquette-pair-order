/-
V84R_Phase. A phase of every coefficient of the actual prefix jets. If each
event slope is real (sign 1) or i times real (sign -1) and the density
readings are real, a coefficient is real or i times real according to the
product of the signs of its slots. This passes through the whole recursion
of C.8, C.9: products, reciprocals, exponentials, series and integrals.
No integrability, no smallness and no convergence is assumed.
-/
import FH.C86Z_Torus
import FH.V84Z_Law
import FH.V84Z_Terms

open MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84R
open Classical Function FH.W13 FH.W13.Slot FH.C86Z FH.C

variable {α : Type} {σ : α → ℂ}

def sg (σ : α → ℂ) : Option α → ℂ
  | none => 1
  | some a => σ a

/-- sign of a slot code -/
def Sg (σ : α → ℂ) (u : Slot α) : ℂ := ∏ i, sg σ (u i)

theorem Sg_merge {u v : Slot α} (h : Slot.sep u v) : Sg σ (Slot.merge u v) = Sg σ u * Sg σ v := by
  unfold Sg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Slot.merge
  rcases h i with e | e <;> rw [e]
  · simp [sg]
  · cases u i <;> simp [sg]

theorem Sg_vacant : Sg σ (vacant : Slot α) = 1 := by simp [Sg, sg, vacant]

/-- the phase condition -/
def Ph (σ : α → ℂ) (A : Jet α) : Prop := ∀ u, conj (A u) = Sg σ u * A u

variable {A B : Jet α}

theorem Ph.base {z : ℂ} (h : conj z = z) : Ph σ (Jet.base z) := fun u => by
  rw [Jet.base_cf]
  split
  · next e => rw [e, Sg_vacant, one_mul, h]
  · simp
theorem Ph.zero : Ph σ (0 : Jet α) := fun u => by simp
theorem Ph.one : Ph σ (1 : Jet α) := Ph.base (map_one _)
theorem Ph.add (a : Ph σ A) (b : Ph σ B) : Ph σ (A + B) := fun u => by
  rw [Jet.add_cf, map_add, a, b, mul_add]
theorem Ph.neg (a : Ph σ A) : Ph σ (-A) := fun u => by rw [Jet.neg_cf, map_neg, a, mul_neg]
theorem Ph.sub (a : Ph σ A) (b : Ph σ B) : Ph σ (A - B) := by
  rw [sub_eq_add_neg]; exact a.add b.neg
theorem Ph.sum {ι : Type*} {s : Finset ι} {f : ι → Jet α} (h : ∀ j ∈ s, Ph σ (f j)) :
    Ph σ (∑ j ∈ s, f j) := fun u => by
  rw [Jet.sum_cf, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => h j hj u
theorem Ph.tsum {ι : Type*} {f : ι → Jet α} (h : ∀ j, Ph σ (f j)) : Ph σ (sumJ f) := fun u => by
  unfold sumJ
  rw [Complex.conj_tsum, ← tsum_mul_left]
  exact tsum_congr fun j => h j u
theorem Ph.int {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → Jet α} (h : ∀ ω, Ph σ (f ω)) :
    Ph σ (intJ μ f) := fun u => by
  unfold intJ
  rw [← integral_conj, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun ω => h ω u)

variable [Fintype α]

theorem Ph.zero_real (a : Ph σ A) : conj (Jet.zeroProbe A) = Jet.zeroProbe A := by
  have := a vacant
  rwa [Sg_vacant, one_mul] at this

theorem Ph.mul (a : Ph σ A) (b : Ph σ B) : Ph σ (A * B) := fun w => by
  simp only [Jet.prod_cf, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  split
  · next h => rw [map_mul, a, b, ← h.2, Sg_merge h.1]; ring
  · simp
theorem Ph.prod {ι : Type*} {s : Finset ι} {f : ι → Jet α} (h : ∀ j ∈ s, Ph σ (f j)) :
    Ph σ (∏ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact Ph.one
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))
theorem Ph.pow (a : Ph σ A) (n : ℕ) : Ph σ (A ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact Ph.one
  | succ n ih => rw [pow_succ]; exact ih.mul a
theorem Ph.tail (a : Ph σ A) : Ph σ (tailJ A) := a.sub (Ph.base a.zero_real)
theorem Ph.exp (a : Ph σ A) : Ph σ (expJ A) := by
  refine (Ph.base ?_).mul (Ph.sum fun n _ => (Ph.base ?_).mul (a.tail.pow n))
  · rw [← Complex.exp_conj, a.zero_real]
  · rw [map_inv₀, Complex.conj_natCast]
theorem Ph.inv (a : Ph σ A) : Ph σ (invJ A) := by
  have h : conj (Jet.zeroProbe A)⁻¹ = (Jet.zeroProbe A)⁻¹ := by rw [map_inv₀, a.zero_real]
  exact (Ph.base h).mul (Ph.sum fun n _ => (((Ph.base h).mul a.tail).neg).pow n)
theorem Ph.ratio (p : Prop) (a : Ph σ A) (b : Ph σ B) : Ph σ (ratioJ p A B) := by
  unfold ratioJ; split <;> [exact a.mul b.inv; exact Ph.zero]

theorem Ph.linear {f : α → ℂ} (h : ∀ a, conj (f a) = σ a * f a) : Ph σ (C86Z.linear f) := fun u => by
  by_cases hu : u = vacant
  · have := zero_linear f
    change C86Z.linear f vacant = 0 at this
    rw [hu, this]; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hi
    have e : u = update (update u i none) i (some a) := by simp [← ha]
    have hl := linear_leg f (update u i none) i (by simp) a
    rw [← e] at hl
    rw [hl]
    split
    · next hv =>
      have : Sg σ u = σ a := by
        rw [e, hv]
        unfold Sg
        rw [Finset.prod_eq_single i]
        · simp [sg]
        · intro j _ hj; simp [hj, sg, vacant]
        · simp
      rw [this, h]
    · simp

/-! ## the recursion of Part C -/
section recursion
variable {M : PM} {U V : Pot M} {F : Fam M 0} {L L' : Label M 0} {n : ℕ}

def PhI (σ : α → ℂ) (W : InnerJ α M) : Prop := ∀ Q ω, Ph σ (W.wi Q ω)
def PhP (σ : α → ℂ) (P : PotJ α U) : Prop := ∀ a ω G, Ph σ (P.val a ω G)
def PhL (σ : α → ℂ) (K : LabelJ α L) : Prop := ∀ ω G θ s, Ph σ (K.val ω G θ s)
def PhF (σ : α → ℂ) (H : FamJ α F) : Prop := ∀ a, PhL σ (H.lab a)

variable {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L} {K' : LabelJ α L'} {H : FamJ α F}

theorem PhP.on (h : PhP σ P) (X ω G) : Ph σ (P.on X ω G) := Ph.tsum fun a => by
  unfold PotJ.read; split <;> [exact Ph.zero; exact h _ _ _]
theorem ph_inside (hw : PhI σ W) (hu : PhP σ P) (Q G ω) : Ph σ (insideJ W P Q G ω) :=
  (hw Q ω).mul (hu.on _ _ _).exp
theorem earlier_real (q : Tr M n) (i : Fin n) (ω G) : conj (earlier q i ω G) = earlier q i ω G := by
  unfold earlier
  rw [map_prod]
  exact Finset.prod_congr rfl fun _ _ => Complex.conj_ofReal _
theorem ph_trial (hw : PhI σ W) (hu : PhP σ P) (hk : PhL σ K) (q : Tr M n) (i : Fin n) (ω G) :
    Ph σ (trialJ W P K q i ω G) :=
  Ph.ratio _ (Ph.int fun _ => Ph.int fun _ => ((ph_inside hw hu _ _ _).mul (hk _ _ _ _)).mul
    (Ph.base (earlier_real _ _ _ _))) (Ph.int fun _ => ph_inside hw hu _ _ _)
theorem ph_exclude {A : Jet α} (L : Label M 0) (R : ℝ) (G : ML M) (h : Ph σ A) : Ph σ (excludeJ L R G A) := by
  unfold excludeJ; split <;> [exact Ph.zero; exact h]
theorem ph_correction (hw : PhI σ W) (hu : PhP σ P) (hk : PhL σ K) (R ω G) :
    Ph σ (correctionJ W P K R ω G) :=
  ph_exclude _ _ _ (Ph.int fun _ => Ph.sum fun _ _ => ph_trial hw hu hk _ _ _ _)
theorem ph_newPot (hw : PhI σ W) (hu : PhP σ P) (hf : PhF σ H) (R b j) : PhP σ (newPotJ W P H R b j) :=
  fun a ω G => ph_correction hw hu (hf a.1) R ω G
theorem ph_res (hw : PhI σ W) (hu : PhP σ P) (hf : PhF σ H) (R b j Q ω G) :
    Ph σ (resJ W P H R b j Q ω G) :=
  Ph.one.sub (((ph_newPot hw hu hf R b j).on _ _ _).neg).exp
theorem ph_particle (hw : PhI σ W) (hu : PhP σ P) (hf : PhF σ H) (R b c₀) (p : Particle F b) :
    PhL σ (particleJ W P H R b c₀ p) := by
  cases p with
  | inl a => exact hf a
  | inr a => exact fun ω G _ _ => (ph_correction hw hu (hf a.1) R ω G).neg
theorem ph_choose (p : Prop) [d : Decidable p] (ha : PhL σ K) (hb : PhL σ K') : PhL σ (chooseJ p K K') := by
  cases d with
  | isTrue _ => exact ha
  | isFalse _ => exact hb
theorem ph_newFam (hw : PhI σ W) (hu : PhP σ P) (hf : PhF σ H) (R b j c₀ ε) :
    PhF σ (newFamJ W P H R b j c₀ ε) := by
  rintro (c | a | ⟨k,a⟩)
  · intro ω G θ s
    refine (Ph.base ?_).mul (Ph.prod fun i _ => ph_particle hw hu hf R b c₀ _ _ _ _ _)
    rw [map_inv₀, Complex.conj_natCast]
  · exact hf a.1
  · refine ph_choose _ ?_ (ph_choose _ ?_ ?_)
    · exact fun ω G θ s => (hf a.1 _ _ _ _).mul (Ph.base (Complex.conj_ofReal _))
    · refine fun ω G θ s => (hf a.1 _ _ _ _).mul (Ph.sum fun i _ => (Ph.base ?_).mul (ph_res hw hu hf R b j _ _ _))
      rw [map_mul, earlier_real, Complex.conj_ofReal]
    · exact fun ω G q s => ph_exclude _ _ _ (Ph.sum fun i _ =>
        (ph_trial hw hu (hf a.1) _ _ _ _).mul (ph_res hw hu hf R b j _ _ _)).neg
theorem ph_stage (hw : PhI σ W) (hf : PhF σ H) (c : Cst) (R₀ : ℝ) (k : ℕ) :
    PhP σ (stageJ W c R₀ H k).pot ∧ PhF σ (stageJ W c R₀ H k).fam := by
  induction k with
  | zero => exact ⟨fun a => Empty.elim a, hf⟩
  | succ k ih =>
    rw [stageJ]
    refine ⟨?_, ph_newFam hw ih.1 ih.2 _ _ _ _ _⟩
    rintro (a | a) ω G
    · exact ih.1 a ω G
    · exact ph_newPot hw ih.1 ih.2 _ _ _ a ω G
end recursion

/-! ## the torus -/
section torus
open FH.PA FH.PB FH.R6 FH.HI FH.AR FH.C86Z.Physical FH.W13.Interface
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {T X E : Type} [Fintype T] [Fintype X] [Fintype E]
  {c : Cst} {R₀ : ℝ} {r : Readout J T} {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- densities have sign 1 -/
def esg (z : E → ℂ) : Coord T X E → ℂ := Sum.elim (fun _ => 1) z

theorem ph_path {ι : Type} [Fintype ι] {z : E → ℂ} {w : ℂ} {f : T → X → ℂ} {a : ι → ℂ} {g : ι → E → ℂ}
    (hw : conj w = w) (hf : ∀ t x, conj (f t x) = f t x) (ha : ∀ i, conj (a i) = a i)
    (hg : ∀ i e, conj (g i e) = z e * g i e) :
    Ph (esg (T := T) (X := X) z) (pathJ w f a g 0) := by
  refine (Ph.base hw).mul (((Ph.base ?_).mul (Ph.exp (Ph.linear ?_))).mul
    (Ph.prod fun i _ => (Ph.base ?_).add (Ph.linear ?_)))
  · simp
  · rintro (⟨t,x⟩ | e)
    · simp [exposure, esg, hf]
    · simp [exposure]
  · simp [ha]
  · rintro (⟨t,x⟩ | e)
    · simp [eventOnly]
    · simp [eventOnly, esg, hg]

/-- The slopes: sign z e (1 real, -1 imaginary) for each event probe. -/
structure Slopes (r : Readout J T) (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ)
    (z : E → ℂ) : Prop where
  read : ∀ t f, conj (r.read t f) = r.read t f
  ord : ∀ s a e, conj (ρ s a e) = z e * ρ s a e
  ver : ∀ s v e, conj (τ s v e) = z e * τ s v e

theorem sample_real {u : T → ℝ} (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J) (t : T) (f : ℝ → ℝ) :
    conj ((Readout.sample u hu).read t f) = (Readout.sample u hu).read t f := Complex.conj_ofReal _

theorem start_real (hD : D.Good) {κ : ℝ} (a) (γ G θ s) :
    conj (((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ s (turn 1)) =
      ((C86Z.Physical.init b ε P hor d J κ).lab a).f γ G θ s (turn 1) := by
  have ht : (turn 1 : FH.C.Fld) = fun i => (((if i = 3 then 1 else 0 : ℝ)) : ℂ) := by
    funext i; unfold turn; split <;> simp
  refine Complex.conj_eq_iff_im.mpr ?_
  change (if cfg b ε hor d J a.1 θ.1 then f0 b ε P hor d J κ a.1 γ.1 θ.1 (turn 1) else 0).im = 0
  rw [ht]
  split_ifs
  · exact f0_re hD b ε P hor d J κ a.1 γ.1 θ.1 _
  · rfl

/-- **Phase of the actual potential**, at every history, marker set and stage. -/
theorem ph_pot (hD : D.Good) {z : E → ℂ} (h : Slopes r ρ τ z) (N : ℕ) :
    PhP (esg (T := T) (X := Pl d) z) (potN b ε P hor d J c R₀ r ρ τ N) := by
  refine (ph_stage ?_ ?_ c R₀ N).1
  · intro Q γ
    refine ph_path (map_one _) (fun t x => h.read _ _) (fun _ => map_one _) fun i e => ?_
    unfold ordinary
    split
    · generalize γ.1.1.2.2 i = q
      cases q with
      | inl a => exact h.ord _ _ _
      | inr m => simp
    · simp
  · intro a γ G θ s
    refine ph_path ?_ (fun t x => h.read _ _) (fun i => ?_) fun i e => h.ver _ _ _
    · exact start_real hD a γ G θ s
    · unfold Physical.factor; split <;> simp

/-- **Phase of W** of (H10), bare part included. -/
theorem ph_W (hD : D.Good) {z : E → ℂ} (h : Slopes r ρ τ z) (N : ℕ) (γ : HB d J) :
    Ph (esg (T := T) (X := Pl d) z) (V84Z.WJ b ε P hor d J c R₀ r ρ τ N γ) := by
  refine Ph.add (Ph.add (Ph.linear ?_) (Ph.sum fun i _ => ?_)) ((ph_pot hD h N).on _ _ _)
  · rintro (⟨t,x⟩ | e)
    · simp [exposure, esg, V84Z.dens, h.read]
    · simp [exposure]
  · have hl : Ph (esg (T := T) (X := Pl d) z) (linear (eventOnly (V84Z.slope d J ρ γ i))) := by
      refine Ph.linear ?_
      rintro (⟨t,x⟩ | e)
      · simp [eventOnly]
      · simp only [eventOnly, esg, Sum.elim_inr]
        unfold V84Z.slope
        generalize γ.1.1.2.2 i = q
        cases q with
        | inl a => exact h.ord _ _ _
        | inr m => simp
    have hq (q : ℝ) : Ph (esg (T := T) (X := Pl d) z) (Jet.base (q : ℂ)) := Ph.base (Complex.conj_ofReal q)
    have h2 := hq (1/2)
    have h3 := hq (1/3)
    have h4 := hq (1/4)
    push_cast at h2 h3 h4
    exact ((hl.sub (h2.mul (hl.pow 2))).add (h3.mul (hl.pow 3))).sub (h4.mul (hl.pow 4))
end torus

/-! ## the blocks and the pair factors -/

/-- phase with an extra constant t -/
def PhT (σ : α → ℂ) (t : ℂ) (A : Jet α) : Prop := ∀ u, conj (A u) = t * Sg σ u * A u

theorem PhT.probe {t s : ℂ} {q : α → ℂ} (i : Fin 4) (h : PhT σ t A)
    (hq : ∀ a, conj (q a) * σ a = s * q a) :
    PhT σ (t * s) (probe q i A) := fun u => by
  unfold C86Z.probe
  split
  · next hu =>
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e : Sg σ (update u i (some a)) = σ a * Sg σ u := by
      unfold Sg
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      rw [hu, update_self]
      simp only [sg, one_mul]
      congr 1
      exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [map_mul, h, e]
    linear_combination (t * Sg σ u * A (update u i (some a))) * hq a
  · simp

variable {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type} [Fintype ι]

/-- current slots carry sign -1, density slots sign 1; coefficients real -/
def ts : Fin 4 → ℂ := ![-1, 1, -1, 1]

structure Cur (p : Fin 4 → Coord T X E → ℂ) (z : E → ℂ) : Prop where
  shape : V84Z.Shape p
  real : ∀ i a, conj (p i a) = p i a
  cur : ∀ e, (p 0 (.inr e) = 0 ∧ p 2 (.inr e) = 0) ∨ z e = -1

theorem Cur.blk {p : Fin 4 → Coord T X E → ℂ} {z : E → ℂ} (h : Cur p z) {Φ : Jet (Coord T X E)}
    (hΦ : Ph (esg z) Φ) (S : Finset (Fin 4)) :
    conj (V84Z.blk p Φ S) = (((List.finRange 4).filter (· ∈ S)).map ts).prod * V84Z.blk p Φ S := by
  have key : ∀ (l : List (Fin 4)), PhT (esg z) ((l.map ts).prod) (probes p Φ l) := by
    intro l
    induction l with
    | nil => intro u; simpa using hΦ u
    | cons i l ih =>
      rw [List.map_cons, List.prod_cons, mul_comm]
      have hs : ∀ a, p i a = 0 ∨ esg (T := T) (X := X) z a = ts i := by
        rintro (⟨t,x⟩ | e)
        · fin_cases i
          · exact Or.inl (h.shape.ev0 t x)
          · exact Or.inr rfl
          · exact Or.inl (h.shape.ev2 t x)
          · exact Or.inr rfl
        · fin_cases i
          · exact (h.cur e).imp (fun q => q.1) id
          · exact Or.inl (h.shape.de1 e)
          · exact (h.cur e).imp (fun q => q.2) id
          · exact Or.inl (h.shape.de3 e)
      refine PhT.probe i ih (fun a => ?_)
      rcases hs a with e | e
      · rw [e]; simp
      · rw [e, h.real, mul_comm]
  have := key ((List.finRange 4).filter (· ∈ S)) vacant
  rw [Sg_vacant, mul_one] at this
  exact this

/-- **The pair factor of (H22) is purely imaginary at every history**: R dW_a
plus the mixed block W_{av}, for real offsets and real densities. -/
theorem Cur.pair {p : Fin 4 → Coord T X E → ℂ} {z : E → ℂ} (h : Cur p z) {Φ : Jet (Coord T X E)}
    (hΦ : Ph (esg z) Φ) {f : T → X → ℂ} {g : ι → E → ℂ} (hf : ∀ t x, conj (f t x) = f t x)
    (hg : ∀ i e, conj (g i e) = z e * g i e) (o1 o3 : ℝ) :
    (V84Z.pairS (p 0) (p 1) o1 (V84Z.blk p Φ {0}) (V84Z.blk p Φ {1}) (V84Z.blk p Φ {0,1}) f g).re = 0 ∧
    (V84Z.pairS (p 2) (p 3) o3 (V84Z.blk p Φ {2}) (V84Z.blk p Φ {3}) (V84Z.blk p Φ {2,3}) f g).re = 0 := by
  have im {w : ℂ} (hw : conj w = -w) : w.re = 0 := by
    have := congrArg Complex.re hw
    rw [Complex.conj_re, Complex.neg_re] at this
    linarith
  have hr (i) : conj (V84Z.rd (p i) f) = V84Z.rd (p i) f := by
    unfold V84Z.rd
    simp only [map_sum, map_mul, h.real, hf]
  have hs (q : Coord T X E → ℂ) (hq : ∀ a, conj (q a) = q a) (hc : ∀ e, q (.inr e) = 0 ∨ z e = -1) :
      conj (∑ i, V84Z.sl q (g i)) = -∑ i, V84Z.sl q (g i) := by
    unfold V84Z.sl
    simp only [map_sum, map_mul, hq, hg, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
    rcases hc e with e' | e' <;> rw [e'] <;> ring
  have b0 := h.blk hΦ {0}
  have b1 := h.blk hΦ {1}
  have b2 := h.blk hΦ {2}
  have b3 := h.blk hΦ {3}
  have b01 := h.blk hΦ {0,1}
  have b23 := h.blk hΦ {2,3}
  rw [show (List.finRange 4).filter (· ∈ ({0} : Finset (Fin 4))) = [0] by decide] at b0
  rw [show (List.finRange 4).filter (· ∈ ({1} : Finset (Fin 4))) = [1] by decide] at b1
  rw [show (List.finRange 4).filter (· ∈ ({2} : Finset (Fin 4))) = [2] by decide] at b2
  rw [show (List.finRange 4).filter (· ∈ ({3} : Finset (Fin 4))) = [3] by decide] at b3
  rw [show (List.finRange 4).filter (· ∈ ({0,1} : Finset (Fin 4))) = [0,1] by decide] at b01
  rw [show (List.finRange 4).filter (· ∈ ({2,3} : Finset (Fin 4))) = [2,3] by decide] at b23
  simp [ts] at b0 b1 b2 b3 b01 b23
  constructor <;> refine im ?_ <;> unfold V84Z.pairS
  · rw [map_add, map_mul, map_add, map_add, map_add, hr, b0, b1, b01, Complex.conj_ofReal,
      hs (p 0) (h.real 0) fun e => (h.cur e).imp (fun q => q.1) id]
    ring
  · rw [map_add, map_mul, map_add, map_add, map_add, hr, b2, b3, b23, Complex.conj_ofReal,
      hs (p 2) (h.real 2) fun e => (h.cur e).imp (fun q => q.2) id]
    ring
end FH.V84R
#print axioms FH.V84R.ph_stage
#print axioms FH.V84R.ph_pot
#print axioms FH.V84R.ph_W
#print axioms FH.V84R.Cur.blk
#print axioms FH.V84R.Cur.pair
