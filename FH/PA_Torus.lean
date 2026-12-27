/-
FH.PA_Torus: the periodic kernel `ZT` at zero potential, without graph and flags, is the sum over events of `FH.PA_Ev` on the finite set of words of the torus. No axioms, no `sorry`.
-/
import FH.PA_Ev
import FH.P_Hold
import FH.R3_Pot

open MeasureTheory Matrix FH.AR FH.HX.Pm
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.PA
open FHG (okT tunits perW tbox redT er)
open FH.P (TH evs evs_mem)
variable (d : ℕ)
/-- words of the torus -/
abbrev KT (d : ℕ) := Fin d × Fin d → Letter
/-- restriction of a word to the fundamental domain -/
def res (w : Word) : KT d := fun i => w ((i.1.1 : ℤ), (i.2.1 : ℤ))
variable {d}
lemma mem_dom {x : Site} : x ∈ (tbox d 1).sites ↔ (0 ≤ x.1 ∧ x.1 < d) ∧ 0 ≤ x.2 ∧ x.2 < d := by
  unfold Box.sites tbox; simp [Finset.mem_product, Finset.mem_Ico]
lemma dom_eq {x : Site} (h : x ∈ (tbox d 1).sites) : ∃ i : Fin d × Fin d, x = ((i.1.1 : ℤ), (i.2.1 : ℤ)) := by
  obtain ⟨⟨a, b⟩, c, e⟩ := mem_dom.mp h
  exact ⟨(⟨x.1.toNat, by omega⟩, ⟨x.2.toNat, by omega⟩), Prod.ext (by simp [a]) (by simp [c])⟩
lemma dom_mem (i : Fin d × Fin d) : (((i.1.1 : ℤ), (i.2.1 : ℤ)) : Site) ∈ (tbox d 1).sites := mem_dom.mpr ⟨⟨by simp, by simp⟩, by simp, by simp⟩
lemma res_eq {w w' : Word} : res d w = res d w' ↔ ∀ x ∈ (tbox d 1).sites, w x = w' x := by
  constructor
  · intro h x hx; obtain ⟨i, rfl⟩ := dom_eq hx; exact congrFun h i
  · intro h; funext i; exact h _ (dom_mem i)
lemma perW_at (α : KT d) (i : Fin d × Fin d) : perW α ((i.1.1 : ℤ), (i.2.1 : ℤ)) = α i := by
  have h : 0 < d := by have := i.1.2; omega
  unfold perW; rw [dif_pos h]; congr 1
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (((i.1.1 : ℤ)) % d).toNat = i.1.1; rw [Int.emod_eq_of_lt (by simp) (by simp)]; simp
  · show (((i.2.1 : ℤ)) % d).toNat = i.2.1; rw [Int.emod_eq_of_lt (by simp) (by simp)]; simp
lemma res_perW (α : KT d) : res d (perW α) = α := funext fun i => perW_at α i
lemma redT_dom (h : 0 < d) (x : Site) : redT d x ∈ (tbox d 1).sites := by
  have : (0:ℤ) < d := by exact_mod_cast h
  exact mem_dom.mpr ⟨⟨Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩, Int.emod_nonneg _ this.ne', Int.emod_lt_of_pos _ this⟩
lemma app_res {u : Unit1} (hu : u.x ∈ (tbox d 1).sites) {w w' : Word} (h : res d w = res d w') : (u.app w).map (res d) = (u.app w').map (res d) := by
  unfold Unit1.app
  rw [res_eq.mp h _ hu]
  split_ifs
  · simp only [Option.map_some, Option.some.injEq]; rw [res_eq] at h ⊢
    intro x hx; by_cases e : x = u.x
    · subst e; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]; exact h x hx
  · rfl
lemma units_res : ∀ (us : List Unit1) (hu : ∀ u ∈ us, u.x ∈ (tbox d 1).sites) (w w' : Word), res d w = res d w' → (runUnits us w).map (res d) = (runUnits us w').map (res d)
  | [], _, w, w', h => by simp [runUnits, h]
  | u :: us, hu, w, w', h => by
    have h1 := app_res (hu u List.mem_cons_self) h
    simp only [runUnits]
    cases e : u.app w with
    | none => rw [e] at h1; cases e' : u.app w' with
      | none => rfl
      | some v => rw [e'] at h1; simp at h1
    | some v => rw [e] at h1; cases e' : u.app w' with
      | none => rw [e'] at h1; simp at h1
      | some v' =>
        rw [e'] at h1; simp only [Option.map_some, Option.some.injEq] at h1
        exact units_res us (fun x hx => hu x (List.mem_cons_of_mem _ hx)) v v' h1
/-- action of an event on the words of the torus -/
def fT (e : FreeEvent) (α : KT d) : Option (KT d) := (runUnits (tunits d e) (perW α)).map (res d)
lemma tun_dom (h : 0 < d) (e : FreeEvent) : ∀ u ∈ tunits d e, u.x ∈ (tbox d 1).sites := fun u hu => by
  unfold tunits at hu; obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu; exact redT_dom h _
lemma fT_eq (h : 0 < d) (e : FreeEvent) (w : Word) : (runUnits (tunits d e) w).map (res d) = fT e (res d w) :=
  units_res _ (tun_dom h e) _ _ (res_perW _).symm
/-- the list of the events -/
def lis (d : ℕ) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : List Timed := List.ofFn fun i => ⟨ts i, tunits d (ev i), (ev i).isPin⟩
lemma lis_succ {n : ℕ} (ts : Fin (n+1) → ℝ) (ev : Fin (n+1) → FreeEvent) : lis d ts ev = lis d (Fin.init ts) (Fin.init ev) ++ [⟨ts (Fin.last n), tunits d (ev (Fin.last n)), (ev (Fin.last n)).isPin⟩] := by
  unfold lis; rw [List.ofFn_succ']; simp [Fin.init, List.concat_eq_append]
lemma run_lis (h : 0 < d) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (w : Word), (run (lis d ts ev) w).map (res d) = rn fT n ev (res d w)
  | 0, ts, ev, w => by simp [lis, run, rn]
  | n+1, ts, ev, w => by
    rw [lis_succ, FH.Fin.run_append]
    have ih := run_lis h n (Fin.init ts) (Fin.init ev) w
    show _ = (rn fT n (Fin.init ev) (res d w)).bind (fT (ev (Fin.last n)))
    rw [← ih]
    cases e : run (lis d (Fin.init ts) (Fin.init ev)) w with
    | none => rfl
    | some v =>
      simp only [Option.bind_some, Option.map_some, run]; rw [← fT_eq h]
      cases runUnits (tunits d (ev (Fin.last n))) v <;> rfl
lemma lis_sorted {n : ℕ} {ts : Fin n → ℝ} (hs : StrictMono ts) (ev : Fin n → FreeEvent) : (lis d ts ev).Pairwise fun a b => a.t < b.t := by
  unfold lis; rw [List.pairwise_ofFn]; exact fun i j h => hs h
lemma chron_lis {n : ℕ} {ts : Fin n → ℝ} (hs : StrictMono ts) (ev : Fin n → FreeEvent) : chron (lis d ts ev) = lis d ts ev := FH.R3.chron_eq (List.Perm.refl _) (lis_sorted hs ev)
/-- **the occupation integral is `oc`** -/
lemma occ_lis (h : 0 < d) (φ : KT d → ℝ) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (w : Word) (T : ℝ), StrictMono ts → (∀ i, 0 < ts i ∧ ts i < T) → 0 ≤ T → (rn fT n ev (res d w)).isSome →
    IntervalIntegrable (fun t => φ (res d (wordAt w (lis d ts ev) t))) volume 0 T ∧ ∫ t in (0:ℝ)..T, φ (res d (wordAt w (lis d ts ev) t)) = oc φ fT n ts ev (res d w) T
  | 0, ts, ev, w, T, _, _, _, _ => by
    have : ∀ t, wordAt w (lis d ts ev) t = w := fun t => by simp [wordAt, lis, chron, run]
    simp only [this]; exact ⟨intervalIntegrable_const, by rw [intervalIntegral.integral_const]; simp [oc]⟩
  | n+1, ts, ev, w, T, hs, hT, T0, hr => by
    set s := ts (Fin.last n) with hsd
    have s0 := hT (Fin.last n)
    have hsi : StrictMono (Fin.init ts) := fun i j hij => hs (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hlt : ∀ i, Fin.init ts i < s := fun i => hs (Fin.castSucc_lt_last i)
    have hr' : (rn fT n (Fin.init ev) (res d w)).isSome := by
      by_contra hc; rw [Option.not_isSome_iff_eq_none] at hc
      have : rn fT (n+1) ev (res d w) = none := by show (rn fT n (Fin.init ev) (res d w)).bind _ = none; rw [hc]; rfl
      rw [this] at hr; simp at hr
    obtain ⟨i1, e1⟩ := occ_lis h φ n (Fin.init ts) (Fin.init ev) w s hsi (fun i => ⟨(hT _).1, hlt i⟩) s0.1.le hr'
    -- before the last event
    have a1 : ∀ t, t < s → wordAt w (lis d ts ev) t = wordAt w (lis d (Fin.init ts) (Fin.init ev)) t := fun t ht => by
      unfold wordAt; rw [lis_succ, List.filter_append]
      have : List.filter (fun a : Timed => decide (a.t ≤ t)) [⟨s, tunits d (ev (Fin.last n)), (ev (Fin.last n)).isPin⟩] = [] := by simp [ht]
      rw [this, List.append_nil]
    -- after it
    have a2 : ∀ t, s < t → φ (res d (wordAt w (lis d ts ev) t)) = ao φ (rn fT (n+1) ev (res d w)) := fun t ht => by
      have f : (lis d ts ev).filter (fun a => decide (a.t ≤ t)) = lis d ts ev := by
        refine List.filter_eq_self.mpr fun a ha => ?_
        obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp ha
        simpa using ((hs.monotone (Fin.le_last i)).trans ht.le)
      unfold wordAt; rw [f, chron_lis hs]
      have r := run_lis h (n+1) ts ev w
      obtain ⟨β, hβ⟩ := Option.isSome_iff_exists.mp hr
      rw [hβ] at r ⊢
      obtain ⟨v, hv, hv'⟩ := Option.map_eq_some_iff.mp r
      rw [hv]; simp only [Option.getD_some]; rw [hv']; rfl
    have j1 : IntervalIntegrable (fun t => φ (res d (wordAt w (lis d ts ev) t))) volume 0 s := i1.congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      have : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
      filter_upwards [this] with t ht hm
      rw [Set.uIoc_of_le s0.1.le] at hm
      show _ = _; rw [a1 t (lt_of_le_of_ne hm.2 ht)])
    have j2 : IntervalIntegrable (fun t => φ (res d (wordAt w (lis d ts ev) t))) volume s T := (intervalIntegrable_const (c := ao φ (rn fT (n+1) ev (res d w)))).congr_ae (by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      refine Filter.Eventually.of_forall fun t hm => ?_
      rw [Set.uIoc_of_le s0.2.le] at hm; exact (a2 t hm.1).symm)
    refine ⟨j1.trans j2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals j1 j2]
    have k1 : ∫ t in (0:ℝ)..s, φ (res d (wordAt w (lis d ts ev) t)) = ∫ t in (0:ℝ)..s, φ (res d (wordAt w (lis d (Fin.init ts) (Fin.init ev)) t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      have : ∀ᵐ t : ℝ, t ≠ s := by simp [ae_iff]
      filter_upwards [this] with t ht hm
      rw [Set.uIoc_of_le s0.1.le] at hm; rw [a1 t (lt_of_le_of_ne hm.2 ht)]
    have k2 : ∫ t in s..T, φ (res d (wordAt w (lis d ts ev) t)) = (T - s) * ao φ (rn fT (n+1) ev (res d w)) := by
      rw [intervalIntegral.integral_congr_ae (g := fun _ => ao φ (rn fT (n+1) ev (res d w))) (Filter.Eventually.of_forall fun t hm => by
        rw [Set.uIoc_of_le s0.2.le] at hm; exact a2 t hm.1), intervalIntegral.integral_const, smul_eq_mul]
    rw [k1, k2, e1, add_comm]; rfl

/-! ## the weight -/
/-- number of bits -/
def cn (α : KT d) : ℝ := ∑ i, ((α i).n : ℝ)
lemma count_res (w : Word) : (count (tbox d 1).sites w : ℝ) = cn (res d w) := by
  unfold count cn; push_cast
  refine (Finset.sum_bij (fun (i : Fin d × Fin d) _ => (((i.1.1 : ℤ), (i.2.1 : ℤ)) : Site)) (fun i _ => dom_mem i) (fun i _ j _ hij => ?_) (fun x hx => ?_) fun i _ => rfl).symm
  · simp only [Prod.mk.injEq, Nat.cast_inj] at hij; exact Prod.ext (Fin.ext hij.1) (Fin.ext hij.2)
  · obtain ⟨i, rfl⟩ := dom_eq hx; exact ⟨i, Finset.mem_univ _, rfl⟩
/-- tilt times displacement -/
def dsp (y : FHG.Fld) : FreeEvent → ℝ | .move _ h a _ a' _ => (if h then y.b1 else y.b2) * ((a.n - a'.n : ℤ) : ℝ) | .pin .. => 0
/-- rate of an event -/
def rt (P : Params) (g : ℝ) (y : FHG.Fld) (e : FreeEvent) : ℝ := amplitude P g e * Real.exp (dsp y e) * (1 + y.s * FHG.skw y.hor e)
lemma oc_smul (k : ℝ) (φ : KT d → ℝ) : ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (α : KT d) (T : ℝ), oc (fun α => k * φ α) fT n ts ev α T = k * oc φ fT n ts ev α T
  | 0, _, _, _, _ => by unfold oc; ring
  | n+1, ts, ev, α, T => by
    unfold oc; rw [oc_smul k φ n]
    have : ∀ o : Option (KT d), ao (fun α => k * φ α) o = k * ao φ o := fun o => by cases o <;> simp [ao]
    rw [this]; ring
lemma acts_TH {J : ℕ} (w : Word) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) : (TH d J w ts ev).acts = chron (lis d ts ev) := by
  unfold FHG.THist.acts FHG.THist.nodes TH lis; simp [FHG.Graph.empty]
lemma PhiT0 (d J : ℕ) (w l m) : FHG.PhiT (fun _ _ _ => 0) d J w l m = 0 := by unfold FHG.PhiT; simp
open Classical in
/-- **the weight of `ZT` at zero potential is the weight of the event sum** -/
theorem weightT_ev (h : 0 < d) {J : ℕ} (hJ : 0 < J) (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs : |y.s| ≤ 1 / 2) (α : KT d) {n : ℕ} {ts : Fin n → ℝ} (ht : ts ∈ Simp n J) (ev : Fin n → FreeEvent) :
    FHG.weightT P g y (fun _ _ _ => 0) (TH d J (perW α) ts ev) = er (Real.exp (-(y.v * P.ν * FHG.tvol d J))) *
      if (∀ i, okT d (ev i)) ∧ rn fT n ev α = some α then er (we (fun α => -(P.τ * P.μ + y.v) * cn α) fT (rt P g y) n ts ev α J) else 0 := by
  have R : (run (chron (lis d ts ev)) (perW α)).map (res d) = rn fT n ev α := by rw [chron_lis ht.2, run_lis h, res_perW]
  have c1 : (∃ v, run (TH d J (perW α) ts ev).acts (perW α) = some v ∧ ∀ x ∈ (tbox d 1).sites, v x = perW α x) ↔ rn fT n ev α = some α := by
    rw [acts_TH, ← R, Option.map_eq_some_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [← res_eq, res_perW]
  unfold FHG.weightT
  by_cases C : (∀ i, okT d (ev i)) ∧ rn fT n ev α = some α
  · rw [if_pos C, if_pos ⟨C.1, c1.mpr C.2⟩]
    have hO : (TH d J (perW α) ts ev).occ = oc cn fT n ts ev α J := by
      have := (occ_lis h cn n ts ev (perW α) J ht.2 ht.1 (Nat.cast_nonneg J) (by rw [res_perW, C.2]; rfl)).2
      rw [res_perW] at this; rw [← this]
      unfold FHG.THist.occ; rw [acts_TH, chron_lis ht.2]
      exact intervalIntegral.integral_congr fun t _ => count_res _
    have sk : ∀ e, okT d e → 0 ≤ 1 + y.s * FHG.skw y.hor e := fun e he => by
      have : |FHG.skw y.hor e| ≤ 2 := by
        cases e with
        | move x h' a b a' b' => exact FHG.skw_le _ _ _ _ _ _ _ he.2
        | pin x a a' => simp [FHG.skw]
      have := abs_mul y.s (FHG.skw y.hor e) ▸ mul_le_mul hs this (abs_nonneg _) (by norm_num)
      have := (abs_le.mp this).1; linarith
    have sF : FHG.skewF y (TH d J (perW α) ts ev).fl = er (∏ i, (1 + y.s * FHG.skw y.hor (ev i))) := (ENNReal.ofReal_prod_of_nonneg fun i _ => sk _ (C.1 i)).symm
    have am : ∀ e, 0 ≤ amplitude P g e := fun e => by have := P.hτ; cases e <;> unfold amplitude <;> positivity
    have ex : ∑ i, y.vec i * current P (tbox d J) (TH d J (perW α) ts ev).fl.2.2 (TH d J (perW α) ts ev).occ i = ∑ i, dsp y (ev i) + y.v * ((TH d J (perW α) ts ev).occ - P.ν * FHG.tvol d J) := by
      rw [Fin.sum_univ_three]
      have v : (tbox d J).vol = FHG.tvol d J := by
        have l : (tbox d J).len = J := if_pos hJ
        unfold Box.vol FHG.tvol; rw [l]; show (d:ℝ) * d * J = _; ring
      show y.b1 * (∑ i, (match ev i with | .move _ h a _ a' _ => if h = true then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0)) + y.b2 * (∑ i, (match ev i with | .move _ h a _ a' _ => if h = false then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0)) + y.v * (_ - P.ν * (tbox d J).vol) = _
      rw [v, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      show y.b1 * (match ev i with | .move _ h a _ a' _ => if h = true then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0) + y.b2 * (match ev i with | .move _ h a _ a' _ => if h = false then ((a.n - a'.n : ℤ) : ℝ) else 0 | .pin .. => 0) = _
      cases ev i with
      | move x h' a b a' b' => cases h' <;> simp [dsp]
      | pin x a a' => simp [dsp]
    show er ((∏ i, amplitude P g (ev i)) * Real.exp (P.τ * P.μ * (TH d J (perW α) ts ev).occ + ∑ i, y.vec i * current P (tbox d J) (TH d J (perW α) ts ev).fl.2.2 (TH d J (perW α) ts ev).occ i + FHG.PhiT _ d J _ _ _)) * _ = _
    rw [sF, ex, PhiT0, hO, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => am _) (Real.exp_pos _).le)]
    congr 1
    unfold we rt
    rw [oc_smul, Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
    have : Real.exp (P.τ * P.μ * oc cn fT n ts ev α J + (∑ i, dsp y (ev i) + y.v * (oc cn fT n ts ev α J - P.ν * FHG.tvol d J)) + 0) =
        Real.exp (∑ i, dsp y (ev i)) * (Real.exp (-(-(P.τ * P.μ + y.v) * oc cn fT n ts ev α J)) * Real.exp (-(y.v * P.ν * FHG.tvol d J))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · rw [if_neg C, if_neg fun h' => C ⟨h'.1, c1.mp h'.2⟩, mul_zero]

open Classical in
/-- events of the torus -/
def evo (d : ℕ) : Finset FreeEvent := (evs d).filter (okT d)
open Classical in
lemma evo_mem {e : FreeEvent} : e ∈ evo d ↔ okT d e := by unfold evo; rw [Finset.mem_filter]; exact ⟨And.right, fun h => ⟨evs_mem d h, h⟩⟩
abbrev EvT (d : ℕ) := {e : FreeEvent // e ∈ evo d}
lemma rn_sub (n : ℕ) (ev : Fin n → EvT d) (α : KT d) : rn (fun e : EvT d => fT e.1) n ev α = rn fT n (fun i => (ev i).1) α := by
  induction n with
  | zero => rfl
  | succ n ih => show (rn _ n (Fin.init ev) α).bind _ = _; rw [ih]; rfl
lemma oc_sub (φ : KT d → ℝ) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → EvT d) (α : KT d) (T : ℝ) : oc φ (fun e : EvT d => fT e.1) n ts ev α T = oc φ fT n ts (fun i => (ev i).1) α T := by
  induction n generalizing T with
  | zero => rfl
  | succ n ih => unfold oc; rw [ih, rn_sub]; rfl
/-- the generator of the event sum -/
def GT (P : Params) (g : ℝ) (y : FHG.Fld) : Matrix (KT d) (KT d) ℂ :=
  -(diagonal fun α => ((-(P.τ * P.μ + y.v) * cn α : ℝ) : ℂ)) + evB (fun e : EvT d => fT e.1) (fun e => rt P g y e.1)
lemma rt_nonneg (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs : |y.s| ≤ 1 / 2) {e : FreeEvent} (he : okT d e) : 0 ≤ rt P g y e := by
  have : |FHG.skw y.hor e| ≤ 2 := by
    cases e with
    | move x h' a b a' b' => exact FHG.skw_le _ _ _ _ _ _ _ he.2
    | pin x a a' => simp [FHG.skw]
  have := abs_mul y.s (FHG.skw y.hor e) ▸ mul_le_mul hs this (abs_nonneg _) (by norm_num)
  have := (abs_le.mp this).1
  have am : 0 ≤ amplitude P g e := by have := P.hτ; cases e <;> unfold amplitude <;> positivity
  exact mul_nonneg (mul_nonneg am (Real.exp_pos _).le) (by linarith)
/-- **`Z_per` at zero potential is a trace** -/
theorem Zper_trace (h : 0 < d) {J : ℕ} (hJ : 0 < J) (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs : |y.s| ≤ 1 / 2) :
    FHG.Zper P g y (fun _ _ _ => 0) d J = er (Real.exp (-(y.v * P.ν * FHG.tvol d J)) * (E (((J : ℝ) : ℂ) • GT (d := d) P g y)).trace.re) := by
  classical
  have pos : ∀ α, 0 ≤ (E (((J : ℝ) : ℂ) • GT (d := d) P g y) α α).re := fun α => by
    obtain ⟨X, hX⟩ := isExp_exists (GT (d := d) P g y) (J : ℝ)
    have e0 : E (((J : ℝ) : ℂ) • GT (d := d) P g y) α α = X α α := by rw [isExp_eq hX α α]; rfl
    rw [e0]
    refine (kernel_nonneg _ _ (fun β γ => ⟨?_, Complex.ofReal_im _⟩) (Nat.cast_nonneg J) hX α α).1
    show 0 ≤ (((∑ e : EvT d, _ : ℝ)) : ℂ).re
    rw [Complex.ofReal_re]
    exact Finset.sum_nonneg fun e _ => by split_ifs; exacts [rt_nonneg P hg y hs (evo_mem.mp e.2), le_rfl]
  have c2 : FHG.Zper P g y (fun _ _ _ => 0) d J = ∑ w : KT d, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex (tbox d J) n, FHG.weightT P g y (fun _ _ _ => 0) (TH d J (perW w) ts ev) := by
    unfold FHG.Zper FHG.ZT
    rw [show FHG.er (g ^ (Finset.univ.filter fun v => (FHG.Graph.empty.node v).src ≠ 0).card * Real.exp (FHG.edgeXT .empty y.vec)) = 1 by simp [FHG.edgeXT, FHG.Graph.empty], one_mul]
    simp only [mul_one]; rfl
  have S : ∀ n, simplex (tbox d J) n = Simp n J := fun n => by
    ext u
    have l : (tbox d J).t1 = J := by show (0:ℝ) + (tbox d J).len = J; rw [zero_add]; exact if_pos hJ
    show StrictMono u ∧ (∀ i, (0:ℝ) < u i ∧ u i < (tbox d J).t1) ↔ _
    rw [l]; exact and_comm
  show _ = ENNReal.ofReal _
  rw [c2, Matrix.trace, Complex.re_sum, ENNReal.ofReal_mul (Real.exp_pos _).le]
  simp only [Matrix.diag_apply]
  rw [ENNReal.ofReal_sum_of_nonneg fun α _ => pos α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  unfold GT
  have D := dyson_ev (fun α : KT d => -(P.τ * P.μ + y.v) * cn α) (fun e : EvT d => fT e.1) (fun e => rt P g y e.1) (fun e => rt_nonneg P hg y hs (evo_mem.mp e.2)) (Nat.cast_nonneg J) α α
  rw [D, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  have inj : Function.Injective fun (ev : Fin n → EvT d) i => (ev i).1 := fun a b hab => funext fun i => Subtype.ext (congrFun hab i)
  rw [S n, ← inj.tsum_eq (f := fun ev : Fin n → FreeEvent => ∫⁻ ts in Simp n J, FHG.weightT P g y (fun _ _ _ => 0) (TH d J (perW α) ts ev)), tsum_fintype, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun ev _ => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun (simp_meas n J) fun ts hts => ?_
    beta_reduce
    rw [weightT_ev h hJ P hg y hs α hts, rn_sub]
    unfold we; rw [oc_sub]
    congr 1
    exact if_congr (and_iff_right fun i => evo_mem.mp (ev i).2) rfl rfl
  · intro ev hev
    have : ∀ i, okT d (ev i) := by
      by_contra hc
      refine hev ((setLIntegral_congr_fun (simp_meas n J) fun ts hts => ?_).trans lintegral_zero)
      beta_reduce; rw [weightT_ev h hJ P hg y hs α hts, if_neg fun h' => hc h'.1, mul_zero]
    exact ⟨fun i => ⟨ev i, evo_mem.mpr (this i)⟩, rfl⟩
end FH.PA
#print axioms FH.PA.weightT_ev
#print axioms FH.PA.Zper_trace
