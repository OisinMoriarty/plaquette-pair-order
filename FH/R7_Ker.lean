/-
FH.R7_Ker: lower bounds for the kernel from one explicit family of histories (Lemma D.1 and the frame of Lemma D.3, l. 3093, 3125): a list of free events with a time interval for each, and the
prescribed actions, in a fixed order. The potential is only bounded below. No axioms, no `sorry`.
-/
import FH.R7_Word
import FH.R3_Pot
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH FH.Fin

inductive It | act (a : Timed) | fr (e : FreeEvent) (lo hi : ℝ)
/-- possible times of an item -/
def It.has : It → ℝ → Prop | .act a, t => t = a.t | .fr _ lo hi, t => lo < t ∧ t < hi
def inst : List It → List ℝ → List Timed
  | [], _ => []
  | .act a :: p, l => a :: inst p l
  | .fr e _ _ :: p, t :: l => ⟨t, e.units, e.isPin⟩ :: inst p l
  | .fr _ _ _ :: p, [] => inst p []
def frs : List It → List (FreeEvent × ℝ × ℝ)
  | [] => []
  | .act _ :: p => frs p
  | .fr e lo hi :: p => (e, lo, hi) :: frs p
def acs : List It → List Timed
  | [] => []
  | .act a :: p => a :: acs p
  | .fr _ _ _ :: p => acs p
def runI : List It → Word → Option Word
  | [], w => some w
  | .act a :: p, w => (runUnits a.us w).bind (runI p)
  | .fr e _ _ :: p, w => (runUnits e.units w).bind (runI p)
abbrev InT (q : FreeEvent × ℝ × ℝ) (t : ℝ) : Prop := q.2.1 < t ∧ t < q.2.2
def blt (x y : It) : Prop := ∀ s t, x.has s → y.has t → s < t

theorem inst_has : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l → ∀ y ∈ inst p l, ∃ x ∈ p, x.has y.t
  | [], _, _, y, h => by simp [inst] at h
  | .act a :: p, l, f, y, h => by
    simp only [inst, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, k⟩ := inst_has p l f y h; exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
  | .fr e lo hi :: p, l, f, y, h => by
    cases f with
    | cons f1 f2 =>
      simp only [inst, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨_, List.mem_cons_self, f1⟩
      · obtain ⟨x, hx, k⟩ := inst_has p _ f2 y h; exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
theorem frs_has : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l → ∀ t ∈ l, ∃ x ∈ p, x.has t
  | [], l, f, y, h => by cases f; simp at h
  | .act a :: p, l, f, y, h => by obtain ⟨x, hx, k⟩ := frs_has p l f y h; exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
  | .fr e lo hi :: p, l, f, y, h => by
    cases f with
    | cons f1 f2 =>
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, f1⟩
      · obtain ⟨x, hx, k⟩ := frs_has p _ f2 y h; exact ⟨x, List.mem_cons_of_mem _ hx, k⟩
theorem inst_lt : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l → p.Pairwise blt → (inst p l).Pairwise fun a b => a.t < b.t
  | [], _, _, _ => List.Pairwise.nil
  | .act a :: p, l, f, h => by
    rw [List.pairwise_cons] at h
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, inst_lt p l f h.2⟩
    obtain ⟨x, hx, k⟩ := inst_has p l f y hy
    exact h.1 x hx _ _ rfl k
  | .fr e lo hi :: p, l, f, h => by
    cases f with
    | cons f1 f2 =>
      rw [List.pairwise_cons] at h
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, inst_lt p _ f2 h.2⟩
      obtain ⟨x, hx, k⟩ := inst_has p _ f2 y hy
      exact h.1 x hx _ _ f1 k
theorem frs_lt : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l → p.Pairwise blt → l.Pairwise (· < ·)
  | [], l, f, _ => by cases f; exact List.Pairwise.nil
  | .act a :: p, l, f, h => frs_lt p l f (List.pairwise_cons.1 h).2
  | .fr e lo hi :: p, l, f, h => by
    cases f with
    | cons f1 f2 =>
      rw [List.pairwise_cons] at h
      refine List.pairwise_cons.2 ⟨fun y hy => ?_, frs_lt p _ f2 h.2⟩
      obtain ⟨x, hx, k⟩ := frs_has p _ f2 y hy
      exact h.1 x hx _ _ f1 k
def mkT (q : FreeEvent × ℝ × ℝ) (t : ℝ) : Timed := ⟨t, q.1.units, q.1.isPin⟩
theorem inst_perm : ∀ (p : List It) (l : List ℝ), List.Forall₂ InT (frs p) l → (inst p l).Perm (acs p ++ List.zipWith mkT (frs p) l)
  | [], l, f => by cases f; exact List.Perm.refl _
  | .act a :: p, l, f => (inst_perm p l f).cons a
  | .fr e lo hi :: p, l, f => by
    cases f with
    | cons f1 f2 => exact ((inst_perm p _ f2).cons _).trans List.perm_middle.symm
theorem run_inst : ∀ (p : List It) (l : List ℝ) (w : Word), List.Forall₂ InT (frs p) l → run (inst p l) w = runI p w
  | [], _, _, _ => rfl
  | .act a :: p, l, w, f => by
    simp only [inst, run, runI]
    cases runUnits a.us w with
    | none => rfl
    | some v => exact run_inst p l v f
  | .fr e lo hi :: p, l, w, f => by
    cases f with
    | cons f1 f2 =>
      simp only [inst, run, runI]
      cases runUnits e.units w with
      | none => rfl
      | some v => exact run_inst p _ v f2

/-! ## The exponent -/
theorem count_bd (R : Finset Site) (w : Word) : |(count R w : ℝ)| ≤ 2 * R.card := by
  have h1 : 0 ≤ count R w := Finset.sum_nonneg fun x _ => by cases w x <;> decide
  have h2 : count R w ≤ 2 * R.card := by
    unfold count; rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => by cases w x <;> decide
  rw [abs_of_nonneg (by exact_mod_cast h1)]; exact_mod_cast h2
theorem occ_bd (Q : Box) (w : Word) (l : List Timed) : |occupation Q w l| ≤ 2 * Q.sites.card * Q.len := by
  unfold occupation
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Q.t0) (b := Q.t1) (C := 2 * Q.sites.card) (f := fun t => (count Q.sites (wordAt w l t) : ℝ)) fun t _ => count_bd _ _
  rw [Real.norm_eq_abs] at this
  rwa [show |Q.t1 - Q.t0| = Q.len by unfold Box.t1; rw [add_sub_cancel_left, abs_of_pos Q.hlen]] at this
theorem disp_bd (hor : Bool) {n : ℕ} (ev : Fin n → FreeEvent) :
    |∑ i, (match ev i with | .move _ h a _ a' _ => if h = hor then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0 : ℝ)| ≤ 2 * n := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 fun i _ => ?_).trans (by simp [mul_comm]))
  cases ev i with
  | pin => simp
  | move x h a b a' b' =>
    simp only
    split
    · cases a <;> cases a' <;> norm_num [Letter.n]
    · simp
theorem cur_bd (P : Params) (Q : Box) {n : ℕ} (ev : Fin n → FreeEvent) {occ β : ℝ} {b : Fin 3 → ℝ} (hb : ∀ i, |b i| ≤ β) (ho : |occ| ≤ 2 * Q.vol) (hv : 0 ≤ Q.vol) :
    |∑ i, b i * current P Q ev occ i| ≤ β * (4 * n + (2 + |P.ν|) * Q.vol) := by
  have β0 : 0 ≤ β := (abs_nonneg _).trans (hb 0)
  have h0 : |current P Q ev occ 0| ≤ 2 * n := disp_bd true ev
  have h1 : |current P Q ev occ 1| ≤ 2 * n := disp_bd false ev
  have h2 : |current P Q ev occ 2| ≤ (2 + |P.ν|) * Q.vol := by
    show |occ - P.ν * Q.vol| ≤ _
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hv]; linarith
  rw [Fin.sum_univ_three]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have := mul_le_mul (hb 0) h0 (abs_nonneg _) β0
  have := mul_le_mul (hb 1) h1 (abs_nonneg _) β0
  have := mul_le_mul (hb 2) h2 (abs_nonneg _) β0
  linarith

/-- the bound of the exponent -/
def Xp (P : Params) (Q : Box) (β E : ℝ) (k : ℕ) : ℝ := P.τ * |P.μ| * (2 * Q.vol) + β * (4 * k + (2 + |P.ν|) * Q.vol) + E
theorem sites_card (Q : Box) : (Q.sites.card : ℝ) * Q.len = Q.vol := by
  unfold Box.sites Box.vol; rw [Finset.card_product, Int.card_Ico, Int.card_Ico]; simp

/-- **lower bound of the kernel by one family of histories** -/
theorem ker_ge (P : Params) {g : ℝ} (hg : 0 ≤ g) {b : Fin 3 → ℝ} {β E : ℝ} (hb : ∀ i, |b i| ≤ β) {Φ : History → ℝ} (hΦ : ∀ h, -E ≤ Φ h) (Q : Box) {w w' : Word} {pres : List Timed}
    (p : List It) (hp : pres.Perm (acs p)) (ho : p.Pairwise blt) (hin : ∀ q ∈ frs p, Q.t0 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ Q.t1) (hok : ∀ q ∈ frs p, q.1.ok Q.sites)
    {v : Word} (hr : runI p w = some v) (hv : ∀ x ∈ Q.sites, v x = w' x) :
    ENNReal.ofReal (((frs p).map fun q => amplitude P g q.1 * (q.2.2 - q.2.1)).prod * Real.exp (-(Xp P Q β E (frs p).length))) ≤ kernel P g b Φ Q w w' pres := by
  classical
  set n := (frs p).length with hn
  set F : Fin n → FreeEvent × ℝ × ℝ := fun i => (frs p)[i] with hF
  have fm : ∀ i, F i ∈ frs p := fun i => List.getElem_mem _
  set ev : Fin n → FreeEvent := fun i => (F i).1
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Ioo (F i).2.1 (F i).2.2 with hS
  have amp0 : ∀ e, 0 ≤ amplitude P g e := fun e => by
    have := P.hτ; cases e <;> simp only [amplitude] <;> positivity
  have fa : ∀ ts ∈ S, List.Forall₂ InT (frs p) (List.ofFn ts) := fun ts h => by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i h1 h2 => ?_⟩
    have := h ⟨i, h1⟩ (Set.mem_univ _)
    simpa [hF, InT] using this
  have sub : S ⊆ simplex Q n := fun ts h => by
    refine ⟨?_, fun i => ?_⟩
    · have := frs_lt p _ (fa ts h) ho
      rw [List.pairwise_ofFn] at this; exact fun i j hij => this hij
    · have h1 := h i (Set.mem_univ _); have h2 := hin _ (fm i)
      exact ⟨h2.1.trans_lt h1.1, h1.2.trans_le h2.2.2⟩
  have eqL : ∀ ts ∈ S, allActs pres ts ev = inst p (List.ofFn ts) := fun ts h => by
    have f := fa ts h
    refine FH.R3.chron_eq ((inst_perm p _ f).trans (hp.symm.append (List.Perm.of_eq ?_))) (inst_lt p _ f ho)
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp [ev, hF, mkT]
  have low : ∀ ts ∈ S, ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) ≤ weight P g b Φ Q w w' pres ts ev := fun ts h => by
    unfold weight
    simp only
    rw [if_pos ⟨fun i => hok _ (fm i), v, by rw [eqL ts h, run_inst p _ _ (fa ts h)]; exact hr, hv⟩]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Finset.prod_nonneg fun i _ => amp0 _))
    set l := allActs pres ts ev
    have o1 : |occupation Q w l| ≤ 2 * Q.vol := by have := occ_bd Q w l; rw [mul_assoc, sites_card] at this; exact this
    have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen.le; positivity
    have o2 := cur_bd P Q ev hb o1 v0
    have o3 : |P.τ * P.μ * occupation Q w l| ≤ P.τ * |P.μ| * (2 * Q.vol) := by
      rw [abs_mul, abs_mul, abs_of_pos P.hτ]
      exact mul_le_mul_of_nonneg_left o1 (mul_nonneg P.hτ.le (abs_nonneg _))
    have a1 := (abs_le.1 o2).1; have a2 := (abs_le.1 o3).1; have a3 := hΦ ⟨w, l⟩
    unfold Xp; linarith
  have vol : volume S = ENNReal.ofReal (∏ i, ((F i).2.2 - (F i).2.1)) := by
    rw [hS, Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg fun i _ => by have := hin _ (fm i); linarith]
  have prod : ∀ f : FreeEvent × ℝ × ℝ → ℝ, ((frs p).map f).prod = ∏ i, f (F i) := fun f => by
    rw [← List.prod_ofFn]; congr 1
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => by simp [hF]
  calc _ = ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) * volume S := by
        rw [vol, ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => amp0 _) (Real.exp_pos _).le), prod, Finset.prod_mul_distrib]
        congr 1; ring
    _ = ∫⁻ _ in S, ENNReal.ofReal ((∏ i, amplitude P g (ev i)) * Real.exp (-(Xp P Q β E n))) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ts in S, weight P g b Φ Q w w' pres ts ev := setLIntegral_mono' (MeasurableSet.univ_pi fun i => measurableSet_Ioo) low
    _ ≤ ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev := lintegral_mono_set sub
    _ ≤ ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, weight P g b Φ Q w w' pres ts ev := ENNReal.le_tsum ev
    _ ≤ _ := ENNReal.le_tsum n

/-! ## Lists of events placed in the gaps between the prescribed actions -/
theorem runI_append : ∀ (p q : List It) (w : Word), runI (p ++ q) w = (runI p w).bind (runI q)
  | [], _, _ => rfl
  | .act a :: p, q, w => by
    simp only [List.cons_append, runI]
    cases runUnits a.us w with
    | none => rfl
    | some v => exact runI_append p q v
  | .fr e _ _ :: p, q, w => by
    simp only [List.cons_append, runI]
    cases runUnits e.units w with
    | none => rfl
    | some v => exact runI_append p q v
theorem frs_append : ∀ p q : List It, frs (p ++ q) = frs p ++ frs q
  | [], _ => rfl
  | .act a :: p, q => frs_append p q
  | .fr e lo hi :: p, q => by simp only [List.cons_append, frs, frs_append p q]
theorem acs_append : ∀ p q : List It, acs (p ++ q) = acs p ++ acs q
  | [], _ => rfl
  | .act a :: p, q => by simp only [List.cons_append, acs, acs_append p q]
  | .fr e lo hi :: p, q => acs_append p q
/-- consecutive intervals of length `δ` from `a` on -/
def lay (δ : ℝ) : ℝ → List FreeEvent → List It
  | _, [] => []
  | a, e :: L => .fr e a (a + δ) :: lay δ (a + δ) L
variable {δ : ℝ}
theorem lay_has (hδ : 0 ≤ δ) : ∀ (L : List FreeEvent) (a : ℝ), ∀ x ∈ lay δ a L, ∀ t, x.has t → a < t ∧ t < a + L.length * δ
  | [], _, x, h, _, _ => by simp [lay] at h
  | e :: L, a, x, h, t, k => by
    have l0 : (0 : ℝ) ≤ L.length * δ := by positivity
    simp only [lay, List.mem_cons] at h
    rw [List.length_cons]; push_cast
    rcases h with rfl | h
    · exact ⟨k.1, by have := k.2; linarith⟩
    · have := lay_has hδ L _ x h t k; constructor <;> linarith [this.1, this.2]
theorem lay_blt (hδ : 0 ≤ δ) : ∀ (L : List FreeEvent) (a : ℝ), (lay δ a L).Pairwise blt
  | [], _ => List.Pairwise.nil
  | e :: L, a => List.pairwise_cons.2 ⟨fun x hx s t h1 h2 => h1.2.trans (lay_has hδ L _ x hx t h2).1, lay_blt hδ L _⟩
theorem lay_acs : ∀ (L : List FreeEvent) (a : ℝ), acs (lay δ a L) = []
  | [], _ => rfl
  | _ :: L, a => lay_acs L (a + δ)
theorem lay_run : ∀ (L : List FreeEvent) (a : ℝ) (w : Word), runI (lay δ a L) w = go L w
  | [], _, _ => rfl
  | e :: L, a, w => by
    simp only [lay, runI, go]
    cases runUnits e.units w with
    | none => rfl
    | some v => exact lay_run L _ v
theorem lay_frs (hδ : 0 ≤ δ) : ∀ (L : List FreeEvent) (a : ℝ), ∀ q ∈ frs (lay δ a L), q.1 ∈ L ∧ a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ a + L.length * δ
  | [], _, q, h => by simp [lay, frs] at h
  | e :: L, a, q, h => by
    have l0 : (0 : ℝ) ≤ L.length * δ := by positivity
    simp only [lay, frs, List.mem_cons] at h
    rw [List.length_cons]; push_cast
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self, le_rfl, by simp only; linarith, by simp only; linarith⟩
    · obtain ⟨h1, h2, h3, h4⟩ := lay_frs hδ L _ q h
      exact ⟨List.mem_cons_of_mem _ h1, by linarith, h3, by linarith⟩
theorem lay_len : ∀ (L : List FreeEvent) (a : ℝ), (frs (lay δ a L)).length = L.length
  | [], _ => rfl
  | e :: L, a => by simp only [lay, frs, List.length_cons, lay_len L]
theorem lay_prod (f : FreeEvent → ℝ) : ∀ (L : List FreeEvent) (a : ℝ), ((frs (lay δ a L)).map fun q => f q.1 * (q.2.2 - q.2.1)).prod = (L.map fun e => f e * δ).prod
  | [], _ => rfl
  | e :: L, a => by simp only [lay, frs, List.map_cons, List.prod_cons, lay_prod f L]; rw [add_sub_cancel_left]

/-- the events `L` after time `a`, then the actions with the events that follow them; last time `T` -/
def pg (T : ℝ) : ℝ → List FreeEvent → List (Timed × List FreeEvent) → List It
  | a, L, [] => lay ((T - a) / (L.length + 1)) a L
  | a, L, (b, L') :: r => lay ((b.t - a) / (L.length + 1)) a L ++ .act b :: pg T b.t L' r
/-- times increase from `a` to `T` -/
def Inc (T : ℝ) : ℝ → List (Timed × List FreeEvent) → Prop
  | a, [] => a < T
  | a, (b, _) :: r => a < b.t ∧ Inc T b.t r
def goA : List (Timed × List FreeEvent) → Word → Option Word
  | [], w => some w
  | (b, L) :: r, w => ((runUnits b.us w).bind (go L)).bind (goA r)
theorem Inc.lt {T : ℝ} : ∀ {a : ℝ} {r : List (Timed × List FreeEvent)}, Inc T a r → a < T
  | _, [], h => h
  | _, _ :: _, h => h.1.trans h.2.lt
variable {T : ℝ}
theorem stp {a t : ℝ} (h : a < t) (k : ℕ) : 0 ≤ (t - a) / (k + 1) ∧ a + k * ((t - a) / (k + 1)) < t := by
  have k0 : (0 : ℝ) < k + 1 := by positivity
  refine ⟨div_nonneg (by linarith) k0.le, ?_⟩
  have : (k : ℝ) * ((t - a) / (k + 1)) = (t - a) * (k / (k + 1)) := by ring
  rw [this]
  have : (k : ℝ) / (k + 1) < 1 := by rw [div_lt_one k0]; linarith
  nlinarith
theorem pg_has : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), Inc T a r → ∀ x ∈ pg T a L r, ∀ t, x.has t → a < t ∧ t < T
  | [], a, L, h, x, hx, t, k => by
    have s := stp h L.length; have := lay_has s.1 L a x hx t k; exact ⟨this.1, this.2.trans s.2⟩
  | (b, L') :: r, a, L, h, x, hx, t, k => by
    have s := stp h.1 L.length
    rcases List.mem_append.1 hx with hx | hx
    · have := lay_has s.1 L a x hx t k; exact ⟨this.1, (this.2.trans s.2).trans h.2.lt⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · rw [show t = b.t from k]; exact ⟨h.1, h.2.lt⟩
      · have := pg_has r _ L' h.2 x hx t k; exact ⟨h.1.trans this.1, this.2⟩
theorem pg_blt : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), Inc T a r → (pg T a L r).Pairwise blt
  | [], a, L, h => lay_blt (stp h L.length).1 L a
  | (b, L') :: r, a, L, h => by
    have s := stp h.1 L.length
    refine List.pairwise_append.2 ⟨lay_blt s.1 L a, List.pairwise_cons.2 ⟨fun x hx u t h1 h2 => ?_, pg_blt r _ L' h.2⟩, fun x hx y hy u t h1 h2 => ?_⟩
    · rw [show u = b.t from h1]; exact (pg_has r _ L' h.2 x hx t h2).1
    · have h3 := (lay_has s.1 L a x hx u h1).2.trans s.2
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [show t = b.t from h2]; exact h3
      · exact h3.trans (pg_has r _ L' h.2 y hy t h2).1
theorem pg_acs : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), acs (pg T a L r) = r.map Prod.fst
  | [], a, L => lay_acs L a
  | (b, L') :: r, a, L => by simp only [pg, acs_append, lay_acs, List.nil_append, acs, pg_acs r, List.map_cons]
theorem pg_run : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent) (w : Word), runI (pg T a L r) w = (go L w).bind (goA r)
  | [], a, L, w => by
    simp only [pg, lay_run]; cases go L w <;> rfl
  | (b, L') :: r, a, L, w => by
    simp only [pg, runI_append, lay_run]
    congr 1; funext v
    simp only [runI, goA, Option.bind_assoc]
    congr 1; funext u
    rw [pg_run r]
/-- all event lists -/
def evs (L : List FreeEvent) (r : List (Timed × List FreeEvent)) : List FreeEvent := L ++ r.flatMap Prod.snd
theorem pg_frs : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), Inc T a r → ∀ q ∈ frs (pg T a L r), q.1 ∈ evs L r ∧ a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ T
  | [], a, L, h, q, hq => by
    have s := stp h L.length
    obtain ⟨h1, h2, h3, h4⟩ := lay_frs s.1 L a q hq
    exact ⟨by simpa [evs] using h1, h2, h3, h4.trans s.2.le⟩
  | (b, L') :: r, a, L, h, q, hq => by
    have s := stp h.1 L.length
    simp only [pg, frs_append, frs, List.mem_append] at hq
    rcases hq with hq | hq
    · obtain ⟨h1, h2, h3, h4⟩ := lay_frs s.1 L a q hq
      exact ⟨List.mem_append_left _ h1, h2, h3, (h4.trans s.2.le).trans h.2.lt.le⟩
    · obtain ⟨h1, h2, h3, h4⟩ := pg_frs r _ L' h.2 q hq
      exact ⟨List.mem_append_right _ (by simpa [evs] using h1), h.1.le.trans h2, h3, h4⟩
theorem pg_len : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), (frs (pg T a L r)).length = (evs L r).length
  | [], a, L => by simp [pg, lay_len, evs]
  | (b, L') :: r, a, L => by simp only [pg, frs_append, frs, List.length_append, lay_len, pg_len r]; simp [evs]

/-- `log⁺(1/x)` -/
def lam1 (x : ℝ) : ℝ := logp (1 / x)
/-- cost of the events: `(U + log⁺ (1/gap))` per event -/
def cst (T U : ℝ) : ℝ → List FreeEvent → List (Timed × List FreeEvent) → ℝ
  | a, L, [] => L.length * (U + lam1 (T - a))
  | a, L, (b, L') :: r => L.length * (U + lam1 (b.t - a)) + cst T U b.t L' r
/-- one gap -/
theorem gap_ge (P : Params) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {U : ℝ} (L : List FreeEvent) (hU : Real.log (max 1 (2 / P.τ)) + Real.log (L.length + 1) ≤ U) {x : ℝ} (hx : 0 < x) :
    g ^ pins L * Real.exp (-(L.length * (U + lam1 x))) ≤ (L.map fun e => amplitude P g e * (x / (L.length + 1))).prod := by
  have τ0 := P.hτ
  set c := Real.exp (-(U + lam1 x)) with hc
  have k0 : (0 : ℝ) < L.length + 1 := by positivity
  have key : c ≤ P.τ / 2 * (x / (L.length + 1)) := by
    have m1 : 0 < max 1 (2 / P.τ) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have : Real.log (max 1 (2 / P.τ)) + Real.log (L.length + 1) + Real.log (1 / x) ≤ U + lam1 x := add_le_add hU (le_max_right _ _)
    rw [hc, ← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_mul (by positivity) (by positivity), Real.log_div hx.ne' k0.ne']
    have h3 : Real.log (2 / P.τ) ≤ Real.log (max 1 (2 / P.τ)) := Real.log_le_log (by positivity) (le_max_right _ _)
    have h4 : Real.log (P.τ / 2) = -Real.log (2 / P.τ) := by rw [← Real.log_inv, inv_div]
    rw [one_div, Real.log_inv] at this
    linarith
  have c0 := Real.exp_pos (-(U + lam1 x))
  have e : ∀ M : List FreeEvent, g ^ pins M * c ^ M.length ≤ (M.map fun e => amplitude P g e * (x / (L.length + 1))).prod := by
    intro M
    induction M with
    | nil => simp [pins]
    | cons a M ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
      have p0 : 0 ≤ g ^ pins M * c ^ M.length := by positivity
      have p1 : c ≤ Real.sqrt 2 * P.τ * (x / (L.length + 1)) := key.trans (mul_le_mul_of_nonneg_right (by
        have : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
        nlinarith) (by positivity))
      cases a with
      | move x' o a1 b1 a2 b2 =>
        have : pins (FreeEvent.move x' o a1 b1 a2 b2 :: M) = pins M := by simp [pins, FreeEvent.isPin]
        rw [this]
        calc _ = c * (g ^ pins M * c ^ M.length) := by ring
          _ ≤ _ := mul_le_mul key ih p0 (by positivity)
      | pin x' a1 a2 =>
        have : pins (FreeEvent.pin x' a1 a2 :: M) = pins M + 1 := by simp [pins, FreeEvent.isPin]
        rw [this, pow_succ]
        calc _ = (g * c) * (g ^ pins M * c ^ M.length) := by ring
          _ ≤ _ := mul_le_mul (by
              show _ ≤ Real.sqrt 2 * g * P.τ * _
              calc g * c ≤ g * (Real.sqrt 2 * P.τ * (x / (L.length + 1))) := mul_le_mul_of_nonneg_left p1 h0
                _ = _ := by ring) ih p0 (by simp only [amplitude]; positivity)
  have := e L
  rwa [hc, ← Real.exp_nat_mul, show (L.length : ℝ) * -(U + lam1 x) = -(L.length * (U + lam1 x)) by ring] at this
theorem pg_ge (P : Params) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {U : ℝ} : ∀ (r : List (Timed × List FreeEvent)) (a : ℝ) (L : List FreeEvent), Inc T a r →
    (∀ M ∈ L :: r.map Prod.snd, Real.log (max 1 (2 / P.τ)) + Real.log (M.length + 1) ≤ U) →
    g ^ pins (evs L r) * Real.exp (-(cst T U a L r)) ≤ ((frs (pg T a L r)).map fun q => amplitude P g q.1 * (q.2.2 - q.2.1)).prod
  | [], a, L, h, hU => by
    have := gap_ge P h0 h1 L (hU L List.mem_cons_self) (sub_pos.2 h)
    simpa only [pg, lay_prod, cst, evs, List.flatMap_nil, List.append_nil] using this
  | (b, L') :: r, a, L, h, hU => by
    have k1 := gap_ge P h0 h1 L (hU L List.mem_cons_self) (sub_pos.2 h.1)
    have k2 := pg_ge P h0 h1 r b.t L' h.2 fun M hM => hU M (List.mem_cons_of_mem _ hM)
    simp only [pg, frs_append, frs, List.map_append, List.prod_append, lay_prod, cst]
    have e1 : pins (evs L ((b, L') :: r)) = pins L + pins (evs L' r) := by unfold pins evs; simp [List.countP_append]
    rw [e1, pow_add, neg_add, Real.exp_add]
    calc _ = (g ^ pins L * Real.exp (-(L.length * (U + lam1 (b.t - a))))) * (g ^ pins (evs L' r) * Real.exp (-(cst T U b.t L' r))) := by ring
      _ ≤ _ := mul_le_mul k1 k2 (by positivity) ((by positivity : (0 : ℝ) ≤ _).trans k1)

/-- **the frame of Lemma D.3**: event lists in the gaps give a lower bound -/
theorem ker_pg (P : Params) {g : ℝ} (h0 : 0 ≤ g) (h1 : g ≤ 1) {b : Fin 3 → ℝ} {β E U : ℝ} (hb : ∀ i, |b i| ≤ β) {Φ : History → ℝ} (hΦ : ∀ h, -E ≤ Φ h) (Q : Box) {w w' : Word} {pres : List Timed}
    (L : List FreeEvent) (r : List (Timed × List FreeEvent)) (hp : pres.Perm (r.map Prod.fst)) (hi : Inc Q.t1 Q.t0 r) (hok : ∀ e ∈ evs L r, e.ok Q.sites)
    (hU : ∀ M ∈ L :: r.map Prod.snd, Real.log (max 1 (2 / P.τ)) + Real.log (M.length + 1) ≤ U) {v : Word} (hr : (go L w).bind (goA r) = some v) (hv : ∀ x ∈ Q.sites, v x = w' x) :
    ENNReal.ofReal (g ^ pins (evs L r) * Real.exp (-(cst Q.t1 U Q.t0 L r) - Xp P Q β E (evs L r).length)) ≤ kernel P g b Φ Q w w' pres := by
  have k := ker_ge P h0 hb hΦ Q (w := w) (w' := w') (pres := pres) (pg Q.t1 Q.t0 L r) (by rw [pg_acs]; exact hp) (pg_blt r _ L hi)
    (fun q hq => (pg_frs r _ L hi q hq).2) (fun q hq => hok _ (pg_frs r _ L hi q hq).1) (by rw [pg_run]; exact hr) hv
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) k
  rw [pg_len, sub_eq_add_neg, Real.exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (pg_ge P h0 h1 r _ L hi hU) (Real.exp_pos _).le
#print axioms ker_pg
end FH.R7
