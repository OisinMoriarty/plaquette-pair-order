/-
FH.PA_Pure: **the pure model of G.0: exact trace = path integral.** `Zpure` is `ZexP` (FH.P_Model) with the letters of the plaquette replaced by the pure ones (hard-core bosons `bS` for `b_x`, the tilted exchange
`-½∑(e^{θ} b_x† b_y + h.c.)` for `Ĥ(b)`, `n_x` for `q_x`). `Zper_pure`: `FHG.Zper P g y 0 d J = Zpure`, for `d ≥ 2`, `J ≥ 1`, `g ≥ 0`, `|s| ≤ 1/2`: every normalisation of `FHG.ZT` (amplitudes `τ/2`, `√2 g τ`,
slope, centring, tilts, `1 + s w`) is the one of `ZexP`. No axioms, no `sorry`.
-/
import FH.PA_Torus
import FH.P_Fold
import FH.HX_SA
import FH.P_Tie

open MeasureTheory Matrix FH.AR FH.HX.Pm FH.HI FH.HR FH.HX
open scoped ENNReal ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PA
open FHG (okT tunits perW tbox redT)
open FH.P (TH evs evs_mem lt off2 bondG mvW)

/-! ## the pure trace -/
section pure
variable (L : ℕ) [NeZero L]
/-- tilt of a link: `b₁` on the first direction, `b₂` on the second -/
def tlt (y : FHG.Fld) (e : Link L) : ℝ := if (!e.2) = true then y.b1 else y.b2
/-- the tilted pure exchange Hamiltonian `-½ ∑_{x-y=e_j} (e^{b_j} b_x† b_y + e^{-b_j} b_y† b_x)`, Remark (c) after Lemma A.5 -/
def Hpt (y : FHG.Fld) : SOp L := -((1/2:ℂ) • ∑ e : Link L, ((Real.exp (tlt L y e) : ℂ) • ((bS L e.snd)ᴴ * bS L e.fst) + (Real.exp (-tlt L y e) : ℂ) • ((bS L e.snd)ᴴ * bS L e.fst)ᴴ))
/-- as `KP` of FH.P_Model -/
def KPp (τ μ : ℝ) (y : FHG.Fld) (g : ℝ) : SOp L := -Hpt L y + ((μ + y.v / τ : ℝ) : ℂ) • ∑ x, HX.nx x + (g:ℂ) • ∑ x, (bS L x + (bS L x)ᴴ)
/-- as `Cxy` -/
def Cpp (x y : HI.Site L) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ := (l1 (bS L x))ᴴ * l2 (bS L y) + (l2 (bS L x))ᴴ * l1 (bS L y)
/-- as `SkP` -/
def SkPp (y : FHG.Fld) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ :=
  ∑ e : Link L, if (!e.2) = y.hor then (Real.exp (FH.P.bax y) : ℂ) • Cpp L e.snd e.fst - (Real.exp (-FH.P.bax y) : ℂ) • (Cpp L e.snd e.fst)ᴴ else 0
/-- **the exact trace of the pure model**, same formula as `ZexP` -/
def Zpure (τ μ ν : ℝ) (J : ℕ) (y : FHG.Fld) (g : ℝ) : ℝ :=
  Real.exp (-(y.v * ν * FHG.tvol L J)) * (E (((τ * J : ℝ) : ℂ) • (two (KPp L τ μ y g) + (y.s : ℂ) • SkPp L y))).trace.re
/-- skew field on the link -/
def ske (y : FHG.Fld) (e : Link L) : ℝ := if (!e.2) = y.hor then y.s else 0
variable {L}
lemma l1_add (A B : SOp L) : l1 (A + B) = l1 A + l1 B := by unfold l1; exact add_kronecker _ _ _
lemma l2_add (A B : SOp L) : l2 (A + B) = l2 A + l2 B := by unfold l2; exact kronecker_add _ _ _
lemma l1_smul (c : ℂ) (A : SOp L) : l1 (c • A) = c • l1 A := by unfold l1; exact smul_kronecker _ _ _
lemma l2_smul (c : ℂ) (A : SOp L) : l2 (c • A) = c • l2 A := by unfold l2; exact kronecker_smul _ _ _
lemma two_add (A B : SOp L) : two (A + B) = two A + two B := by unfold two; rw [l1_add, l2_add]; abel
lemma two_smul' (c : ℂ) (A : SOp L) : two (c • A) = c • two A := by unfold two; rw [l1_smul, l2_smul, smul_add]
lemma two_sum {ι : Type*} (s : Finset ι) (A : ι → SOp L) : two (∑ i ∈ s, A i) = ∑ i ∈ s, two (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; have := two_smul' (L := L) 0 0; simpa using this
  | insert a s h ih => rw [Finset.sum_insert h, Finset.sum_insert h, two_add, ih]
lemma l1_st (A : SOp L) : l1 Aᴴ = (l1 A)ᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l2_st (A : SOp L) : l2 Aᴴ = (l2 A)ᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l1_mu (A B : SOp L) : l1 (A * B) = l1 A * l1 B := by unfold l1; rw [← mul_kronecker_mul, one_mul]
lemma l2_mu (A B : SOp L) : l2 (A * B) = l2 A * l2 B := by unfold l2; rw [← mul_kronecker_mul, one_mul]
/-- the doubled generator is the sum of the letters of FH.P_Fold -/
theorem gen_split (τ μ : ℝ) (y : FHG.Fld) (g : ℝ) : two (KPp L τ μ y g) + (y.s : ℂ) • SkPp L y =
    ∑ e : Link L, bondG e.snd e.fst (tlt L y e) (ske L y e) + ((μ + y.v / τ : ℝ) : ℂ) • ∑ x, n2 x + (g:ℂ) • ∑ x, (l1 (bS L x + (bS L x)ᴴ) + l2 (bS L x + (bS L x)ᴴ)) := by
  have a : two (-Hpt L y) + (y.s : ℂ) • SkPp L y = ∑ e : Link L, bondG e.snd e.fst (tlt L y e) (ske L y e) := by
    unfold Hpt SkPp; rw [neg_neg, two_smul', two_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    have h : two ((Real.exp (tlt L y e) : ℂ) • ((bS L e.snd)ᴴ * bS L e.fst) + (Real.exp (-tlt L y e) : ℂ) • ((bS L e.snd)ᴴ * bS L e.fst)ᴴ) =
        (Real.exp (tlt L y e) : ℂ) • ((l1 (bS L e.snd))ᴴ * l1 (bS L e.fst) + (l2 (bS L e.snd))ᴴ * l2 (bS L e.fst)) + (Real.exp (-tlt L y e) : ℂ) • ((l1 (bS L e.snd))ᴴ * l1 (bS L e.fst) + (l2 (bS L e.snd))ᴴ * l2 (bS L e.fst))ᴴ := by
      rw [two_add, two_smul', two_smul']; unfold two
      rw [l1_st, l2_st, l1_mu, l2_mu, l1_st, l2_st, ← conjTranspose_add]
    rw [h]; unfold bondG; congr 1
    unfold ske
    by_cases k : (!e.2) = y.hor
    · have : tlt L y e = FH.P.bax y := by unfold tlt FH.P.bax; rw [k]
      rw [if_pos k, if_pos k, this]; rfl
    · rw [if_neg k, if_neg k]; simp
  unfold KPp; rw [two_add, two_add, two_smul', two_smul', two_sum, two_sum, ← a]
  have : ∀ x, two (HX.nx x) = (n2 x : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) := fun x => rfl
  simp only [this]; unfold two; abel
end pure

/-! ## the letters of an event -/
section ev
variable {L : ℕ} [NeZero L]
/-- the sites of the torus as pairs -/
def vP (L : ℕ) [NeZero L] : HI.Site L ≃ Fin L × Fin L := vE L
/-- the point of a site -/
def pt (i : Fin L × Fin L) : Site := ((i.1.1 : ℤ), (i.2.1 : ℤ))
lemma pt_inj : Function.Injective (pt (L := L)) := fun i j h => by
  simp only [pt, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
lemma res_up (w : Word) (i : Fin L × Fin L) (a : Letter) : res L (Function.update w (pt i) a) = Function.update (res L w) i a := by
  funext j; by_cases h : j = i
  · subst h; show Function.update w (pt j) a (pt j) = _; simp
  · show Function.update w (pt i) a (pt j) = _; rw [Function.update_of_ne h, Function.update_of_ne fun e => h (pt_inj e)]; rfl
lemma redT_pt (i : Fin L × Fin L) : redT L (pt i) = pt i := by
  unfold redT pt; exact Prod.ext (Int.emod_eq_of_lt (by simp) (by simp)) (Int.emod_eq_of_lt (by simp) (by simp))
/-- the neighbour of a link, on the cover -/
lemma redT_nbr (h2 : 2 ≤ L) (e : Link L) : redT L (nbr (pt (vP L e.fst)) (!e.2)) = pt (vP L e.snd) := by
  have L0 : (0:ℤ) < L := by omega
  have k : ∀ x : ZMod L, (((x.val : ℤ) + 1) % L) = ((x + 1).val : ℤ) := fun x => by
    rw [zf_succ h2]; have := ZMod.val_lt x
    split_ifs with h
    · rw [Int.emod_eq_of_lt (by omega) (by omega)]; push_cast; rfl
    · have : (x.val : ℤ) + 1 = L := by omega
      rw [this, Int.emod_self]; rfl
  have k0 : ∀ x : ZMod L, ((x.val : ℤ) % L) = (x.val : ℤ) := fun x => Int.emod_eq_of_lt (by omega) (by have := ZMod.val_lt x; omega)
  obtain ⟨x, j⟩ := e
  cases j
  · refine Prod.ext ?_ ?_
    · exact k x.1
    · show ((x.2.val : ℤ) % L) = ((x.2 + 0 : ZMod L).val : ℤ); rw [add_zero]; exact k0 _
  · refine Prod.ext ?_ ?_
    · show ((x.1.val : ℤ) % L) = ((x.1 + 0 : ZMod L).val : ℤ); rw [add_zero]; exact k0 _
    · exact k x.2
lemma fs_ne2 (h2 : 2 ≤ L) (e : Link L) : e.fst ≠ e.snd := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  intro h; unfold Link.fst Link.snd at h
  have : e1 L e.2 = 0 := by have := congrArg (fun t => t - e.1) h; simpa using this.symm
  cases h2 : e.2 <;> simp [e1, h2] at this
lemma app_pt (w : Word) (i : Fin L × Fin L) (a a' : Letter) : (Unit1.app ⟨pt i, a, a'⟩ w) = if res L w i = a then some (Function.update w (pt i) a') else none := rfl
/-- a move on the words of the torus -/
lemma fT_move (h2 : 2 ≤ L) (e : Link L) (a b a' b' : Letter) (α : KT L) : fT (.move (pt (vP L e.fst)) (!e.2) a b a' b') α =
    if α (vP L e.fst) = a ∧ α (vP L e.snd) = b then some (Function.update (Function.update α (vP L e.fst) a') (vP L e.snd) b') else none := by
  have ne : vP L e.snd ≠ vP L e.fst := fun h => fs_ne2 h2 e ((vP L).injective h).symm
  unfold fT tunits FreeEvent.units
  simp only [List.map_cons, List.map_nil, redT_pt, redT_nbr h2, runUnits]
  rw [app_pt, res_perW]
  by_cases h : α (vP L e.fst) = a
  · rw [if_pos h]; simp only [Option.bind_some]
    rw [app_pt, res_up, res_perW, Function.update_of_ne ne]
    by_cases h' : α (vP L e.snd) = b
    · rw [if_pos h', if_pos ⟨h, h'⟩]; simp only [Option.bind_some, Option.map_some]; rw [res_up, res_up, res_perW]
    · rw [if_neg h', if_neg fun k => h' k.2]; rfl
  · rw [if_neg h, if_neg fun k => h k.1]; rfl
lemma fT_pin (x : HI.Site L) (a a' : Letter) (α : KT L) : fT (.pin (pt (vP L x)) a a') α = if α (vP L x) = a then some (Function.update α (vP L x) a') else none := by
  unfold fT tunits FreeEvent.units
  simp only [List.map_cons, List.map_nil, redT_pt, runUnits]
  rw [app_pt, res_perW]
  by_cases h : α (vP L x) = a
  · rw [if_pos h, if_pos h]; simp only [Option.bind_some, Option.map_some]; rw [res_up, res_perW]
  · rw [if_neg h, if_neg h]; rfl
/-- index of the events: links with four letters, sites with two -/
abbrev Ix (L : ℕ) := (Link L × Letter × Letter × Letter × Letter) ⊕ (HI.Site L × Letter × Letter)
def ie : Ix L → FreeEvent | .inl (e, a, b, a', b') => .move (pt (vP L e.fst)) (!e.2) a b a' b' | .inr (x, a, a') => .pin (pt (vP L x)) a a'
def oi : Ix L → Prop | .inl (e, a, b, a', b') => ordMove a b a' b' = true | .inr (x, a, a') => pinMove a a' = true
instance : DecidablePred (oi (L := L)) := fun i => by rcases i with ⟨e, a, b, a', b'⟩ | ⟨x, a, a'⟩ <;> unfold oi <;> infer_instance
lemma ie_inj : Function.Injective (ie (L := L)) := by
  rintro (⟨⟨x, j⟩, a, b, a', b'⟩ | ⟨x, a, a'⟩) (⟨⟨y, k⟩, c, d, c', d'⟩ | ⟨y, c, c'⟩) h <;> simp only [ie, FreeEvent.move.injEq, FreeEvent.pin.injEq, reduceCtorEq] at h
  · obtain ⟨h1, h2, rfl, rfl, rfl, rfl⟩ := h
    have : x = y := (vP L).injective (pt_inj h1); have : j = k := by simpa using h2
    subst_vars; rfl
  · obtain ⟨h1, rfl, rfl⟩ := h
    have : x = y := (vP L).injective (pt_inj h1); subst this; rfl
open Classical in
lemma evo_ix : evo L = (Finset.univ.filter (oi (L := L))).image ie := by
  ext e; rw [evo_mem, Finset.mem_image]; constructor
  · intro h; cases e with
    | move x hor a b a' b' =>
      obtain ⟨i, rfl⟩ := dom_eq h.1
      exact ⟨.inl (((vP L).symm i, !hor), a, b, a', b'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, by simp [ie, Link.fst, pt]⟩
    | pin x a a' =>
      obtain ⟨i, rfl⟩ := dom_eq h.1
      exact ⟨.inr ((vP L).symm i, a, a'), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩, by simp [ie, pt]⟩
  · rintro ⟨i, hi, rfl⟩
    have := (Finset.mem_filter.mp hi).2
    rcases i with ⟨e, a, b, a', b'⟩ | ⟨x, a, a'⟩ <;> exact ⟨dom_mem _, this⟩
lemma sum_evo (F : FreeEvent → ℝ) : ∑ e : EvT L, F e.1 = ∑ i : Ix L, if oi i then F (ie i) else 0 := by
  classical
  rw [Finset.sum_coe_sort (evo L) F, evo_ix, Finset.sum_image fun a _ b _ h => ie_inj h, Finset.sum_filter]
/-- the words in the folded basis (A15) -/
def ltE : V4 ≃ Letter where
  toFun := lt
  invFun | .e => (false, false) | .d => (true, true) | .c => (true, false) | .s => (false, true)
  left_inv a := by rcases a with ⟨a, b⟩; cases a <;> cases b <;> rfl
  right_inv a := by cases a <;> rfl
lemma sum_ix (F : Ix L → ℝ) : ∑ i, F i = ∑ e, ∑ q, F (.inl (e, q)) + ∑ x, ∑ q, F (.inr (x, q)) := by
  rw [Fintype.sum_sum_type]; exact congrArg₂ _ (Fintype.sum_prod_type _) (Fintype.sum_prod_type _)
def kE : T4 L ≃ KT L := (Equiv.arrowCongr (vP L) ltE)
lemma kE_at (s : T4 L) (x : HI.Site L) : kE s (vP L x) = lt (s x) := by unfold kE; simp [Equiv.arrowCongr, ltE]
/-- entries of the event matrix -/
lemma move_sum (h2 : 2 ≤ L) (P : Params) (g : ℝ) (y : FHG.Fld) (e : Link L) (r t : T4 L) :
    ∑ q : Letter × Letter × Letter × Letter, (if oi (.inl (e, q) : Ix L) then (if fT (ie (.inl (e, q) : Ix L)) (kE t) = some (kE r) then rt P g y (ie (.inl (e, q) : Ix L)) else 0) else 0) =
      open Classical in if off2 e.snd e.fst r t then P.τ * mvW (!e.2) (tlt L y e) (ske L y e) (lt (t e.fst)) (lt (t e.snd)) (lt (r e.fst)) (lt (r e.snd)) else 0 := by
  classical
  have ne : vP L e.fst ≠ vP L e.snd := fun h => fs_ne2 h2 e ((vP L).injective h)
  have key : ∀ a b a' b' : Letter, fT (ie (.inl (e, a, b, a', b') : Ix L)) (kE t) = some (kE r) ↔ off2 e.snd e.fst r t ∧ a = lt (t e.fst) ∧ b = lt (t e.snd) ∧ a' = lt (r e.fst) ∧ b' = lt (r e.snd) := by
    intro a b a' b'
    unfold ie; rw [fT_move h2, kE_at, kE_at]
    constructor
    · intro h; split_ifs at h with h1
      have h := Option.some.inj h
      refine ⟨fun z z1 z2 => ?_, h1.1.symm, h1.2.symm, ?_, ?_⟩
      · have := congrFun h (vP L z)
        rw [Function.update_of_ne fun q => z1 ((vP L).injective q), Function.update_of_ne fun q => z2 ((vP L).injective q), kE_at, kE_at] at this
        exact (ltE.injective this).symm
      · have := congrFun h (vP L e.fst); rwa [Function.update_of_ne ne, Function.update_self, kE_at] at this
      · have := congrFun h (vP L e.snd); rwa [Function.update_self, kE_at] at this
    · rintro ⟨h, rfl, rfl, rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩]; congr 1; funext i
      obtain ⟨z, rfl⟩ := (vP L).surjective i
      by_cases z1 : z = e.snd
      · subst z1; rw [Function.update_self, kE_at]
      · rw [Function.update_of_ne fun q => z1 ((vP L).injective q)]
        by_cases z2 : z = e.fst
        · subst z2; rw [Function.update_self, kE_at]
        · rw [Function.update_of_ne fun q => z2 ((vP L).injective q), kE_at, kE_at, h z z1 z2]
  by_cases k : off2 e.snd e.fst r t
  · rw [if_pos k, Finset.sum_eq_single (lt (t e.fst), lt (t e.snd), lt (r e.fst), lt (r e.snd))]
    · rw [if_pos ((key _ _ _ _).mpr ⟨k, rfl, rfl, rfl, rfl⟩)]
      show (if ordMove _ _ _ _ = true then _ else _) = _
      unfold mvW
      split_ifs with o
      · unfold rt ie amplitude dsp
        have : y.s * FHG.skw y.hor (.move (pt (vP L e.fst)) (!e.2) (lt (t e.fst)) (lt (t e.snd)) (lt (r e.fst)) (lt (r e.snd))) =
            ske L y e * FHG.skw (!e.2) (.move (0, 0) (!e.2) (lt (t e.fst)) (lt (t e.snd)) (lt (r e.fst)) (lt (r e.snd))) := by
          unfold ske FHG.skw; by_cases q : (!e.2) = y.hor
          · simp only [if_pos q, if_true]
          · simp only [if_neg q, mul_zero, zero_mul]
        dsimp only
        rw [this]; unfold tlt; ring
      · rw [mul_zero]
    · rintro ⟨a, b, a', b'⟩ - hq
      rw [if_neg (c := fT _ _ = _) fun h => hq ?_]
      · simp
      · obtain ⟨-, rfl, rfl, rfl, rfl⟩ := (key _ _ _ _).mp h; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg k]; refine Finset.sum_eq_zero ?_
    rintro ⟨a, b, a', b'⟩ -; rw [if_neg (c := fT _ _ = _) fun h => k ((key _ _ _ _).mp h).1]; simp
lemma pin_sum (P : Params) (g : ℝ) (y : FHG.Fld) (x : HI.Site L) (r t : T4 L) :
    ∑ q : Letter × Letter, (if oi (.inr (x, q) : Ix L) then (if fT (ie (.inr (x, q) : Ix L)) (kE t) = some (kE r) then rt P g y (ie (.inr (x, q) : Ix L)) else 0) else 0) =
      open Classical in if (∀ z, z ≠ x → r z = t z) ∧ pinMove (lt (t x)) (lt (r x)) = true then Real.sqrt 2 * g * P.τ else 0 := by
  classical
  have key : ∀ a a' : Letter, fT (ie (.inr (x, a, a') : Ix L)) (kE t) = some (kE r) ↔ (∀ z, z ≠ x → r z = t z) ∧ a = lt (t x) ∧ a' = lt (r x) := by
    intro a a'
    unfold ie; rw [fT_pin, kE_at]
    constructor
    · intro h; split_ifs at h with h1
      have h := Option.some.inj h
      refine ⟨fun z z1 => ?_, h1.symm, ?_⟩
      · have := congrFun h (vP L z)
        rw [Function.update_of_ne fun q => z1 ((vP L).injective q), kE_at, kE_at] at this
        exact (ltE.injective this).symm
      · have := congrFun h (vP L x); rwa [Function.update_self, kE_at] at this
    · rintro ⟨h, rfl, rfl⟩
      rw [if_pos rfl]; congr 1; funext i
      obtain ⟨z, rfl⟩ := (vP L).surjective i
      by_cases z1 : z = x
      · subst z1; rw [Function.update_self, kE_at]
      · rw [Function.update_of_ne fun q => z1 ((vP L).injective q), kE_at, kE_at, h z z1]
  by_cases k : ∀ z, z ≠ x → r z = t z
  · rw [Finset.sum_eq_single (lt (t x), lt (r x))]
    · rw [if_pos ((key _ _).mpr ⟨k, rfl, rfl⟩)]
      refine if_congr ⟨fun h => ⟨k, h⟩, fun h => h.2⟩ ?_ rfl
      unfold rt ie amplitude dsp FHG.skw; simp
    · rintro ⟨a, a'⟩ - hq
      rw [if_neg (c := fT _ _ = _) fun h => hq ?_]
      · simp
      · obtain ⟨-, rfl, rfl⟩ := (key _ _).mp h; rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg fun h => k h.1]; refine Finset.sum_eq_zero ?_
    rintro ⟨a, a'⟩ -; rw [if_neg (c := fT _ _ = _) fun h => k ((key _ _).mp h).1]; simp
/-- **the generator of the events is the folded pure generator** -/
theorem GT_tw (h2 : 2 ≤ L) (P : Params) (g : ℝ) (y : FHG.Fld) : (GT (d := L) P g y).submatrix kE kE = Pm.tw ((P.τ : ℂ) • (two (KPp L P.τ P.μ y g) + (y.s : ℂ) • SkPp L y)) := by
  classical
  ext r t
  rw [gen_split, tw_smul, tw_add, tw_add, tw_sum, tw_smul, tw_smul, tw_sum, tw_sum]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sum_apply, submatrix_apply, smul_eq_mul]
  unfold GT
  rw [Matrix.add_apply, Matrix.neg_apply]
  have hE : evB (fun e : EvT L => fT e.1) (fun e => rt P g y e.1) (kE r) (kE t) = (P.τ : ℂ) * (∑ e : Link L, Pm.tw (bondG e.snd e.fst (tlt L y e) (ske L y e)) r t + (g:ℂ) * ∑ x, Pm.tw (l1 (bS L x + (bS L x)ᴴ) + l2 (bS L x + (bS L x)ᴴ)) r t) := by
    unfold evB
    rw [sum_evo (L := L) fun e => if fT e (kE t) = some (kE r) then rt P g y e else 0, sum_ix]
    simp only [move_sum h2, pin_sum]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; push_cast
    refine congrArg₂ _ (Finset.sum_congr rfl fun e _ => ?_) (Finset.sum_congr rfl fun x _ => ?_)
    · rw [FH.P.edge_letters (fs_ne2 h2 e).symm (!e.2)]; split_ifs <;> simp
    · rw [FH.P.pin_letters]; split_ifs <;> simp; ring
  have hD : -(diagonal (fun α : KT L => ((-(P.τ * P.μ + y.v) * cn α : ℝ) : ℂ)) (kE r) (kE t)) = (P.τ : ℂ) * (((P.μ + y.v / P.τ : ℝ) : ℂ) * ∑ x, Pm.tw (n2 x) r t) := by
    have τ0 : (P.τ : ℂ) ≠ 0 := by exact_mod_cast P.hτ.ne'
    simp only [FH.P.cnt_letters]
    by_cases q : r = t
    · subst q; simp only [diagonal_apply_eq]
      have : cn (kE r) = ∑ x, ((lt (r x)).n : ℝ) := by unfold cn; rw [← Equiv.sum_comp (vP L)]; exact Finset.sum_congr rfl fun x _ => by rw [kE_at]
      rw [this]; push_cast; field_simp
    · rw [diagonal_apply_ne _ fun h => q (kE.injective h)]; simp [diagonal_apply_ne _ q]
  rw [hE, hD]; ring
end ev

/-! ## exponentials -/
lemma tr_reindex {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (κ : m ≃ n) (A : Matrix n n ℂ) : (E (A.submatrix κ κ)).trace = (E A).trace := by
  obtain ⟨X, hX⟩ := isExp_exists A 1
  have h : FH.A.IsExp (((1:ℝ):ℂ) • A.submatrix κ κ) (X.submatrix κ κ) := by
    unfold FH.A.IsExp at hX ⊢
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    have := Pi.hasSum.1 (Pi.hasSum.1 hX (κ i)) (κ j)
    convert this using 2 with n
    have p : ∀ k : ℕ, (((1:ℝ):ℂ) • A.submatrix κ κ) ^ k = ((((1:ℝ):ℂ) • A) ^ k).submatrix κ κ := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Matrix.submatrix_mul_equiv _ _ κ κ κ]; rfl
    rw [p]; rfl
  have e1 : ∀ i, E (A.submatrix κ κ) i i = X (κ i) (κ i) := fun i => by
    have := isExp_eq h i i; rw [one_smul] at this; exact this.symm
  have e2 : ∀ i, E A i i = X i i := fun i => by have := isExp_eq hX i i; rw [one_smul] at this; exact this.symm
  unfold Matrix.trace; simp only [Matrix.diag_apply, e1, e2]
  exact Equiv.sum_comp κ fun i => X i i
lemma tr_unit {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {W : Matrix m n ℂ} (h1 : W * Wᴴ = 1) (h2 : Wᴴ * W = 1) (X : Matrix n n ℂ) : (E (W * X * Wᴴ)).trace = (E X).trace := by
  obtain ⟨Y, hY⟩ := isExp_exists X 1
  have h : FH.A.IsExp (((1:ℝ):ℂ) • (W * X * Wᴴ)) (W * Y * Wᴴ) := by
    unfold FH.A.IsExp at hY ⊢
    have sm : ∀ (c : ℂ) (A : Matrix n n ℂ), c • (W * A * Wᴴ) = W * (c • A) * Wᴴ := fun c A => by rw [Matrix.mul_smul, Matrix.smul_mul]
    have p : ∀ k : ℕ, (((1:ℝ):ℂ) • (W * X * Wᴴ)) ^ k = W * ((((1:ℝ):ℂ) • X) ^ k) * Wᴴ := fun k => by
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.mul_one, h1]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, sm]
        have : ∀ A B : Matrix n n ℂ, W * A * Wᴴ * (W * B * Wᴴ) = W * (A * B) * Wᴴ := fun A B => by
          calc _ = W * A * (Wᴴ * W) * (B * Wᴴ) := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [h2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        exact this _ _
    refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
    have en : ∀ A : Matrix n n ℂ, (W * A * Wᴴ) i j = ∑ b, (∑ a, W i a * A a b) * Wᴴ b j := fun A => by simp only [mul_apply]
    have q : ∀ k : ℕ, (((k.factorial : ℂ)⁻¹) • (((1:ℝ):ℂ) • (W * X * Wᴴ)) ^ k) i j = ∑ b, (∑ a, W i a * (((k.factorial : ℂ)⁻¹) • (((1:ℝ):ℂ) • X) ^ k) a b) * Wᴴ b j := fun k => by rw [p, sm, en]
    rw [en]; simp only [q]
    exact hasSum_sum fun b _ => (hasSum_sum fun a _ => (Pi.hasSum.1 (Pi.hasSum.1 hY a) b).mul_left _).mul_right _
  have e1 : E (W * X * Wᴴ) = W * Y * Wᴴ := by ext i j; have := isExp_eq h i j; rw [one_smul] at this; exact this.symm
  have e2 : E X = Y := by ext i j; have := isExp_eq hY i j; rw [one_smul] at this; exact this.symm
  rw [e1, e2, Matrix.trace_mul_cycle, h2, Matrix.one_mul]
lemma tr_tw {L : ℕ} [NeZero L] (X : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ) : (E (Pm.tw X)).trace = (E X).trace := tr_unit Wf1 Wf2 X
/-- **Exact expansion at zero potential (pure model)**: the periodic kernel of Part G is the exact trace -/
theorem Zper_pure {L : ℕ} [NeZero L] (h2 : 2 ≤ L) {J : ℕ} (hJ : 0 < J) (P : Params) {g : ℝ} (hg : 0 ≤ g) (y : FHG.Fld) (hs : |y.s| ≤ 1 / 2) :
    FHG.Zper P g y (fun _ _ _ => 0) L J = ENNReal.ofReal (Zpure L P.τ P.μ P.ν J y g) := by
  rw [Zper_trace (by omega) hJ P hg y hs]
  show ENNReal.ofReal _ = _
  unfold Zpure; congr 3
  rw [← tr_reindex (kE (L := L))]
  have : (((J : ℝ) : ℂ) • GT (d := L) P g y).submatrix kE kE = Pm.tw (((P.τ * J : ℝ) : ℂ) • (two (KPp L P.τ P.μ y g) + (y.s : ℂ) • SkPp L y)) := by
    show ((J : ℝ) : ℂ) • (GT (d := L) P g y).submatrix kE kE = _
    rw [GT_tw h2, ← tw_smul, smul_smul]; congr 2; push_cast; exact mul_comm _ _
  rw [this, tr_tw]
end FH.PA
#print axioms FH.PA.GT_tw
#print axioms FH.PA.Zper_pure
