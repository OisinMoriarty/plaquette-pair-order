/-
FH.W13_LocWt. THE localized norm. Coordinates: density at (readout u, time t, site x), and events.
  loc A = sum over event patterns of max over u of sum over density coefficients at u.
It is an instance of the class Wt, so it is an algebra norm. Densities cost their size for ONE readout.
`extract` is the use: bins with separate readouts, no loss in their number.
-/
import FH.W13_LocNorm
import FH.C86Z_Events
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W13
open Classical
open Slot FH.C86Z

variable {U T X E : Type} [Fintype U] [Nonempty U] [Fintype T] [Fintype X] [Fintype E]

/-- event pattern of one coordinate: empty, density, or an event -/
def pat1 : Option (Coord (U × T) X E) → Option (Option E)
  | none => none
  | some (.inl _) => some none
  | some (.inr e) => some (some e)
abbrev Pat (E : Type) := Fin 4 → Option (Option E)
def pat (v : Slot (Coord (U × T) X E)) : Pat E := fun i => pat1 (v i)

/-- every density leg is at the readout u -/
def At (u : U) (v : Slot (Coord (U × T) X E)) : Prop := ∀ i u' t x, v i = some (.inl ((u',t),x)) → u' = u

def leg1 (δ : ℝ) : Option (Coord (U × T) X E) → ℝ
  | some (.inl _) => δ
  | _ => 1

theorem pat_merge (a b : Slot (Coord (U × T) X E)) : pat (Slot.merge a b) = fun i => (pat a i <|> pat b i) := by
  funext i
  unfold pat Slot.merge
  rcases a i with _ | (_|_) <;> rfl

theorem at_merge {u : U} {a b : Slot (Coord (U × T) X E)} (h : sep a b) (m : At u (Slot.merge a b)) : At u a ∧ At u b := by
  refine ⟨fun i u' t x hi => m i u' t x ?_,fun i u' t x hi => m i u' t x ?_⟩
  · simp [Slot.merge, hi]
  · have : a i = none := (h i).resolve_right (by rw [hi]; simp)
    simp [Slot.merge, hi, this]

/-- one pattern, one readout -/
def cell (A : Jet (Coord (U × T) X E)) (p : Pat E) (u : U) : ℝ := ∑ v, if pat v = p ∧ At u v then ‖A v‖ else 0

theorem cell_nn (A : Jet (Coord (U × T) X E)) (p u) : 0 ≤ cell A p u :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> simp

def sel (s : Pat E → U) (v : Slot (Coord (U × T) X E)) : ℝ := if At (s (pat v)) v then 1 else 0

theorem sel_sum (s : Pat E → U) (A : Jet (Coord (U × T) X E)) :
    ∑ v, sel s v * ‖A v‖ = ∑ p, cell A p (s p) := by
  unfold cell
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_eq_single (pat v)]
  · unfold sel; by_cases h : At (s (pat v)) v <;> simp [h]
  · intro p _ hp; simp [Ne.symm hp]
  · simp

theorem prod_le (A B : Jet (Coord (U × T) X E)) (w : Slot (Coord (U × T) X E) → ℝ) (hw : ∀ v, 0 ≤ w v) :
    ∑ v, w v * ‖(A*B) v‖ ≤ ∑ a, ∑ b, if sep a b then w (Slot.merge a b) * (‖A a‖ * ‖B b‖) else 0 := by
  calc _ ≤ ∑ v, ∑ a, ∑ b, w v * (if sep a b ∧ Slot.merge a b = v then ‖A a‖ * ‖B b‖ else 0) := by
        refine Finset.sum_le_sum fun v _ => ?_
        simp only [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (hw v)
        rw [Jet.prod_cf]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
        split_ifs <;> simp
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : sep a b
        · simp [h]
        · simp [h]

theorem leg_merge (δ : ℝ) {a b : Slot (Coord (U × T) X E)} (h : sep a b) :
    ∏ i, leg1 δ (Slot.merge a b i) = (∏ i, leg1 δ (a i)) * ∏ i, leg1 δ (b i) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold Slot.merge
  rcases h i with h | h <;> rw [h]
  · cases b i <;> simp [leg1]
  · rcases a i with _ | (_|_) <;> simp [leg1]

/-- **the localized norm** -/
def Wt.loc (U T X E : Type) [Fintype U] [Nonempty U] [Fintype T] [Fintype X] [Fintype E] : Wt (Coord (U × T) X E) where
  I := Option (Pat E → U)
  fin := inferInstance
  ne := inferInstance
  w := fun
    | none => fun v => ∏ i, leg1 (Fintype.card U : ℝ)⁻¹ (v i)
    | some s => sel s
  nn i v := by
    cases i with
    | none => exact Finset.prod_nonneg fun i _ => by unfold leg1; split <;> positivity
    | some s => dsimp only [sel]; split_ifs <;> norm_num
  vac i := by
    cases i with
    | none => simp [leg1, vacant]
    | some s => exact if_pos fun i u' t x h => by simp [vacant] at h
  pos v := ⟨none,Finset.prod_pos fun i _ => by
    have : (0:ℝ) < Fintype.card U := Nat.cast_pos.2 Fintype.card_pos
    unfold leg1; split <;> positivity⟩
  mul A B a b ha hb i := by
    cases i with
    | none =>
      have ha := ha none
      have hb := hb none
      dsimp only at ha hb ⊢
      refine (prod_le A B _ fun v => Finset.prod_nonneg fun i _ => by unfold leg1; split <;> positivity).trans ?_
      have n : ∀ v : Slot (Coord (U × T) X E), 0 ≤ ∏ i, leg1 (Fintype.card U : ℝ)⁻¹ (v i) :=
        fun v => Finset.prod_nonneg fun i _ => by unfold leg1; split <;> positivity
      refine le_trans ?_ (mul_le_mul ha hb (Finset.sum_nonneg fun v _ => mul_nonneg (n v) (norm_nonneg _))
        ((Finset.sum_nonneg fun v _ => mul_nonneg (n v) (norm_nonneg _)).trans ha))
      rw [Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      split_ifs with h
      · rw [leg_merge _ h]; exact le_of_eq (by ring)
      · exact mul_nonneg (mul_nonneg (n _) (norm_nonneg _)) (mul_nonneg (n _) (norm_nonneg _))
    | some s =>
      have best : ∀ (C : Jet (Coord (U × T) X E)), ∃ m : Pat E → U, ∀ p u, cell C p u ≤ cell C p (m p) := by
        intro C
        choose m hm using fun p => Finite.exists_max (cell C p)
        exact ⟨m,hm⟩
      obtain ⟨m,hm⟩ := best A
      obtain ⟨n,hn⟩ := best B
      have ha := ha (some m)
      have hb := hb (some n)
      dsimp only at ha hb ⊢
      rw [sel_sum] at ha hb
      refine (prod_le A B _ fun v => by unfold sel; split_ifs <;> norm_num).trans ?_
      refine le_trans ?_ (mul_le_mul ha hb (Finset.sum_nonneg fun p _ => cell_nn B p _) ((Finset.sum_nonneg fun p _ => cell_nn A p _).trans ha))
      have key : ∀ x y : Slot (Coord (U × T) X E), (if sep x y then sel s (Slot.merge x y) * (‖A x‖ * ‖B y‖) else 0) ≤
          ∑ p, ∑ q, (if pat x = p ∧ At (s fun i => (p i <|> q i)) x then ‖A x‖ else 0) *
            (if pat y = q ∧ At (s fun i => (p i <|> q i)) y then ‖B y‖ else 0) := by
        intro x y
        have nn : ∀ p q, 0 ≤ (if pat x = p ∧ At (s fun i => (p i <|> q i)) x then ‖A x‖ else 0) *
            (if pat y = q ∧ At (s fun i => (p i <|> q i)) y then ‖B y‖ else 0) := fun p q => by
          refine mul_nonneg ?_ ?_ <;> split_ifs <;> simp
        by_cases h : sep x y ∧ At (s (pat (Slot.merge x y))) (Slot.merge x y)
        · obtain ⟨h,k⟩ := h
          have k' := at_merge h k
          rw [pat_merge] at k'
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun p => ∑ q, (if pat x = p ∧ At (s fun i => (p i <|> q i)) x then ‖A x‖ else 0) *
            (if pat y = q ∧ At (s fun i => (p i <|> q i)) y then ‖B y‖ else 0)) (fun p _ => Finset.sum_nonneg fun q _ => nn p q) (Finset.mem_univ (pat x)))
          beta_reduce
          rw [Finset.sum_eq_single (pat y)]
          · rw [if_pos h, if_pos ⟨rfl,k'.1⟩, if_pos ⟨rfl,k'.2⟩]
            unfold sel; rw [if_pos k, one_mul]
          · intro q _ hq; rw [if_neg (c := pat y = q ∧ _) fun z => hq z.1.symm, mul_zero]
          · simp
        · refine le_trans (le_of_eq ?_) (Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => nn p q)
          by_cases h' : sep x y
          · have : ¬ At (s (pat (Slot.merge x y))) (Slot.merge x y) := fun k => h ⟨h',k⟩
            simp [sel, h', this]
          · simp [h']
      refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => key x y).trans ?_
      have e : ∑ x, ∑ y, ∑ p, ∑ q, (if pat x = p ∧ At (s fun i => (p i <|> q i)) x then ‖A x‖ else 0) *
            (if pat y = q ∧ At (s fun i => (p i <|> q i)) y then ‖B y‖ else 0) =
          ∑ p, ∑ q, cell A p (s fun i => (p i <|> q i)) * cell B q (s fun i => (p i <|> q i)) := by
        simp only [cell, Finset.sum_mul_sum]
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      rw [e, Finset.sum_mul_sum]
      exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ =>
        mul_le_mul (hm p _) (hn q _) (cell_nn B _ _) (cell_nn A _ _)

/-! ### size of the primitives -/
theorem weight_linear (w : Slot (Coord (U × T) X E) → ℝ) (hw : ∀ v, 0 ≤ w v) (f : Coord (U × T) X E → ℂ) :
    ∑ v, w v * ‖linear f v‖ ≤ ∑ i : Fin 4, ∑ a, w (Function.update vacant i (some a)) * ‖f a‖ := by
  have h : ∀ v, w v * ‖linear f v‖ ≤ ∑ i : Fin 4, ∑ a, w v * ‖atom i a (f a) v‖ := by
    intro v
    simp only [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hw v)
    unfold linear
    rw [Jet.sum_cf]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Jet.sum_cf]
    exact norm_sum_le _ _
  refine (Finset.sum_le_sum fun v _ => h v).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (Function.update vacant i (some a))]
  · simp [atom]
  · intro v _ hv; simp [atom, Ne.symm hv]
  · simp

/-- densities cost their size at one readout -/
theorem loc_exposure (f : U × T → X → ℂ) {C : ℝ} (h : ∀ u, ∑ t, ∑ x, ‖f (u,t) x‖ ≤ C) :
    @Jet.nm _ _ (Wt.loc U T X E) (linear (exposure f)) ≤ 4 * C := by
  letI := Wt.loc U T X E
  refine Jet.nm_le fun i => ?_
  refine (weight_linear _ ((Wt.loc U T X E).nn i) _).trans ?_
  have key : ∀ j : Fin 4, ∑ a : Coord (U × T) X E, (Wt.loc U T X E).w i (Function.update vacant j (some a)) * ‖exposure f a‖ ≤ C := by
    intro j
    rw [Fintype.sum_sum_type]
    simp only [exposure, norm_zero, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    cases i with
    | none =>
      have e : ∀ q : (U × T) × X, (∏ k, leg1 (Fintype.card U : ℝ)⁻¹ ((Function.update vacant j (some (Sum.inl q)) : Slot (Coord (U × T) X E)) k)) = (Fintype.card U : ℝ)⁻¹ := by
        intro q
        rw [Finset.prod_eq_single j]
        · simp [leg1]
        · intro k _ hk; simp [Function.update_of_ne hk, vacant, leg1]
        · simp
      change ∑ u, ∑ t, ∑ x, (∏ k, leg1 (Fintype.card U : ℝ)⁻¹ ((Function.update vacant j (some (Sum.inl ((u,t),x))) : Slot (Coord (U × T) X E)) k)) * ‖f (u,t) x‖ ≤ C
      simp only [e, ← Finset.mul_sum]
      have c0 : (0:ℝ) < Fintype.card U := Nat.cast_pos.2 Fintype.card_pos
      rw [inv_mul_le_iff₀ c0]
      refine (Finset.sum_le_card_nsmul _ _ C fun u _ => h u).trans (le_of_eq ?_)
      rw [Finset.card_univ, nsmul_eq_mul]
    | some s =>
      let p : Pat E := Function.update (fun _ => none) j (some none)
      have e : ∀ q : (U × T) × X, pat (Function.update vacant j (some (Sum.inl q)) : Slot (Coord (U × T) X E)) = p := by
        intro q; funext k
        by_cases hk : k = j
        · subst hk; simp [pat, p, pat1]
        · simp [pat, p, pat1, Function.update_of_ne hk, vacant]
      change ∑ u, ∑ t, ∑ x, sel s (Function.update vacant j (some (Sum.inl ((u,t),x)))) * ‖f (u,t) x‖ ≤ C
      rw [Finset.sum_eq_single (s p)]
      · refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun x _ => ?_) (h (s p))
        exact mul_le_of_le_one_left (norm_nonneg _) (by unfold sel; split_ifs <;> norm_num)
      · intro u _ hu
        refine Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero fun x _ => ?_
        have : ¬ At (s (pat (Function.update vacant j (some (Sum.inl ((u,t),x))) : Slot (Coord (U × T) X E))))
            (Function.update vacant j (some (Sum.inl ((u,t),x))) : Slot (Coord (U × T) X E)) := by
          rw [e]
          exact fun k => hu (k j u t x (by simp))
        rw [sel, if_neg this, zero_mul]
      · simp
  refine (Finset.sum_le_card_nsmul _ _ C fun j _ => key j).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

theorem loc_event (g : E → ℂ) : @Jet.nm _ _ (Wt.loc U T X E) (linear (eventOnly g)) ≤ 4 * ∑ e, ‖g e‖ := by
  letI := Wt.loc U T X E
  refine Jet.nm_le fun i => ?_
  refine (weight_linear _ ((Wt.loc U T X E).nn i) _).trans ?_
  have key : ∀ j : Fin 4, ∑ a : Coord (U × T) X E, (Wt.loc U T X E).w i (Function.update vacant j (some a)) * ‖eventOnly g a‖ ≤ ∑ e, ‖g e‖ := by
    intro j
    rw [Fintype.sum_sum_type]
    simp only [eventOnly, norm_zero, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_le_sum fun e _ => mul_le_of_le_one_left (norm_nonneg _) ?_
    cases i with
    | none =>
      refine le_of_eq (Finset.prod_eq_one fun k _ => ?_)
      by_cases hk : k = j
      · subst hk; simp [leg1]
      · simp [Function.update_of_ne hk, vacant, leg1]
    | some s => change sel s _ ≤ 1; unfold sel; split_ifs <;> norm_num
  refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => key j).trans (le_of_eq ?_)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

/-! ### use -/
/-- the coordinates of one readout inside the joint family -/
def put (u : U) : Coord T X E → Coord (U × T) X E
  | .inl (t,x) => .inl ((u,t),x)
  | .inr e => .inr e
def putS (u : U) (v : Slot (Coord T X E)) : Slot (Coord (U × T) X E) := fun i => (v i).map (put u)
/-- the jet of one readout -/
def Jet.pick (u : U) (A : Jet (Coord (U × T) X E)) : Jet (Coord T X E) := fun v => A (putS u v)

theorem put_inj (u : U) : Function.Injective (put u : Coord T X E → Coord (U × T) X E) := by
  rintro (⟨t,x⟩|e) (⟨t',x'⟩|e') h <;> simp_all [put]
theorem putS_inj (u : U) : Function.Injective (putS u : Slot (Coord T X E) → _) :=
  fun v w h => funext fun i => Option.map_injective (put_inj u) (congrFun h i)
theorem putS_at (u : U) (v : Slot (Coord T X E)) : At u (putS u v) := by
  intro i u' t x h
  unfold putS at h
  rcases hv : v i with _ | (⟨t',x'⟩|e) <;> rw [hv] at h <;> simp [put] at h
  exact h.1.1.symm

/-- event pattern of a single readout -/
def pats (v : Slot (Coord T X E)) : Pat E := fun i => match v i with
  | none => none
  | some (.inl _) => some none
  | some (.inr e) => some (some e)
theorem pat_put (u : U) (v : Slot (Coord T X E)) : pat (putS u v) = pats v := by
  funext i
  unfold pat pats putS
  rcases v i with _ | (⟨t,x⟩|e) <;> rfl

/-- **Separate readouts for the bins, no loss in their number.** `S k` is a set of coefficients of the bin k which is
recognized by the event pattern: a pattern belongs to one bin only. -/
theorem extract {K : Type} [Fintype K] (A : Jet (Coord (U × T) X E)) (r : K → U) (S : K → Slot (Coord T X E) → Prop)
    (bin : Pat E → K) (hb : ∀ k v, S k v → bin (pats v) = k) :
    ∑ k, ∑ v, (if S k v then ‖Jet.pick (r k) A v‖ else 0) ≤ @Jet.nm _ _ (Wt.loc U T X E) A := by
  letI := Wt.loc U T X E
  let s : Pat E → U := fun p => r (bin p)
  refine le_trans ?_ (Jet.nw_le (some s) A)
  change _ ≤ ∑ v, sel s v * ‖A v‖
  rw [← Fintype.sum_prod_type']
  let S' : Finset (K × Slot (Coord T X E)) := Finset.univ.filter fun q => S q.1 q.2
  rw [← Finset.sum_filter (s := Finset.univ) (p := fun q : K × Slot (Coord T X E) => S q.1 q.2)
    (f := fun q => ‖Jet.pick (r q.1) A q.2‖)]
  have hs : ∀ q ∈ S', sel s (putS (r q.1) q.2) = 1 := by
    intro q hq
    have h := hb _ _ (Finset.mem_filter.1 hq).2
    unfold sel
    rw [if_pos]
    rw [pat_put]
    change At (r (bin (pats q.2))) _
    rw [h]
    exact putS_at _ _
  have inj : Set.InjOn (fun q : K × Slot (Coord T X E) => putS (r q.1) q.2) S' := by
    intro q hq q' hq' h
    have h1 := hb _ _ (Finset.mem_filter.1 hq).2
    have h2 := hb _ _ (Finset.mem_filter.1 hq').2
    have p : pats q.2 = pats q'.2 := by rw [← pat_put (r q.1), ← pat_put (r q'.1)]; exact congrArg pat h
    have k : q.1 = q'.1 := by rw [← h1, ← h2, p]
    refine Prod.ext k (putS_inj (r q.1) ?_)
    have h : putS (r q.1) q.2 = putS (r q'.1) q'.2 := h
    rw [h, k]
  calc ∑ q ∈ S', ‖Jet.pick (r q.1) A q.2‖ = ∑ q ∈ S', sel s (putS (r q.1) q.2) * ‖A (putS (r q.1) q.2)‖ :=
        Finset.sum_congr rfl fun q hq => by rw [hs q hq, one_mul]; rfl
    _ = ∑ v ∈ S'.image (fun q => putS (r q.1) q.2), sel s v * ‖A v‖ :=
        (Finset.sum_image (f := fun v => sel s v * ‖A v‖) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ =>
        mul_nonneg (by unfold sel; split_ifs <;> norm_num) (norm_nonneg _)

/-- one readout: the old norm -/
theorem mass_pick (u : U) (A : Jet (Coord (U × T) X E)) : (Jet.pick u A).mass ≤ @Jet.nm _ _ (Wt.loc U T X E) A := by
  have h := extract A (fun _ : Unit => u) (fun _ _ => True) (fun _ => ()) (fun _ _ _ => rfl)
  simpa [Jet.mass] using h

#print axioms Wt.loc
#print axioms loc_exposure
#print axioms extract
end FH.W13
