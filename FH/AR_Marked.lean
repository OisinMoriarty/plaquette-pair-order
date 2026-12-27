/-
FH.AR_Marked: marked configurations (the working text.md l. 343-347, 367), their measure, footprints, signed weight, the ordinary integral, and
the bound (A23), which is proved. Statements about them are in FH.AR_StmtA. 

Encoding. `S` = sites (finite, ordered), `Λ` = labels of the site basis. A marked configuration with `n` vertices is
`(v, η₀, u)`: `v k = (letter, input labels, output labels)`, `u` = vertex times, `η₀ x` = failed label of `x` at time 0 (`none` = successful).
The failed pieces are not extra data: a piece starts and ends at vertices only (l. 343), so they are determined by `η₀` and the vertices.
Labels at sites outside `X` are set to the default `e`, so that each configuration occurs once.
-/
import FH.AR_Count
import FH.AR_Event
import FH.A_Site
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Constructions.Pi

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open MeasureTheory Filter Topology Matrix FH.A
open scoped ENNReal

/-- The local data: labels and letters, affine in `h`. `m0 i β α`, `m1 i β α` are local entries `α → β` in the ordered product basis on `X i`;
they are read only at configurations equal to `e` off `X i`. -/
structure Sys (S : Type) where
  Λ : Type
  fin : Fintype Λ
  dec : DecidableEq Λ
  succ : Λ → Bool            -- successful label
  e : Λ
  he : succ e = true
  par : Λ → ZMod 2           -- fermion parity
  hpar : ∀ i, succ i = true → par i = 0
  en : Λ → ℝ                 -- eigenvalue of `h⁽¹⁾+h⁽²⁾`, divided by `a_* t`
  hen : ∀ i, succ i = true → en i = 0
  q : Λ → ℝ                  -- `(N_↑+N_↓)/2 - 2`; the bit count on successes
  ι : Type
  cnt : Countable ι
  deg : ι → ℕ
  X : ι → Finset S
  m0 : ι → (S → Λ) → (S → Λ) → ℂ
  m1 : ι → (S → Λ) → (S → Λ) → ℂ
  B : Type                   -- bonds
  finB : Fintype B
  ends : B → S × S
  C : B → ℂ → Λ → Λ → Λ → Λ → ℂ   -- `C b h i' j' i j`: ordinary entry `(i,j) → (i',j')`
attribute [instance] Sys.fin Sys.dec Sys.cnt Sys.finB

variable {S : Type} [Fintype S] [LinearOrder S] (Y : Sys S)

/-- a vertex: letter, input labels, output labels -/
abbrev Sys.V := Y.ι × (S → Y.Λ) × (S → Y.Λ)
/-- discrete part of a configuration -/
abbrev Sys.Disc := Σ n : ℕ, (Fin n → Y.V) × (S → Option Y.Λ)
instance : Countable Y.V := inferInstance
instance : Countable Y.Disc := inferInstance
/-- **marked configurations** -/
abbrev Sys.Ω := Σ c : Y.Disc, (Fin c.1 → ℝ)

/-- **reference measure**: counting measure in the discrete data, Lebesgue measure on ordered times in `(0,β)` -/
def Sys.ref (β : ℝ) : Measure Y.Ω := Measure.sum fun c : Y.Disc => ((volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 β)).map (Sigma.mk c)

variable {Y}
def mask (l : Y.Λ) : Option Y.Λ := if Y.succ l then none else some l

/-- failed labels after the first `k` vertices -/
def stk {n : ℕ} (v : Fin n → Y.V) (η₀ : S → Option Y.Λ) : ℕ → S → Option Y.Λ
  | 0 => η₀
  | k+1 => fun x => if h : k < n then (if x ∈ Y.X (v ⟨k, h⟩).1 then mask ((v ⟨k, h⟩).2.2 x) else stk v η₀ k x) else stk v η₀ k x

/-- number of vertices up to time `t` -/
def Nt {n : ℕ} (u : Fin n → ℝ) (t : ℝ) : ℕ := (Finset.univ.filter fun k => u k ≤ t).card

/-- failed labels at time `t` -/
def stt (ω : Y.Ω) (t : ℝ) : S → Option Y.Λ := stk ω.1.2.1 ω.1.2.2 (Nt ω.2 t)

/-- consistency: labels vanish off `X`; input labels agree with the failed pieces; `per`: the pieces agree through the seam, otherwise both
ends are successful; initial labels are failed labels -/
structure Valid (per : Bool) (ω : Y.Ω) : Prop where
  off : ∀ k x, x ∉ Y.X (ω.1.2.1 k).1 → (ω.1.2.1 k).2.1 x = Y.e ∧ (ω.1.2.1 k).2.2 x = Y.e
  inp : ∀ k : Fin ω.1.1, ∀ x ∈ Y.X (ω.1.2.1 k).1, stk ω.1.2.1 ω.1.2.2 k x = mask ((ω.1.2.1 k).2.1 x)
  fail : ∀ x l, ω.1.2.2 x = some l → Y.succ l = false
  seam : if per then stk ω.1.2.1 ω.1.2.2 ω.1.1 = ω.1.2.2 else ω.1.2.2 = (fun _ => none) ∧ stk ω.1.2.1 ω.1.2.2 ω.1.1 = fun _ => none

def dtot (ω : Y.Ω) : ℕ := ∑ k, Y.deg (ω.1.2.1 k).1
/-- `T_f` -/
def Tfail (β : ℝ) (ω : Y.Ω) : ℝ := ∫ t in (0:ℝ)..β, ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)

/-! ### Footprint -/
/-- slab `j` -/
def slabS (τ : ℝ) (j : ℕ) : Set ℝ := Set.Ico (j*τ) ((j+1)*τ)
/-- failed times of `x` in slab `j` -/
def Fset (τ : ℝ) (ω : Y.Ω) (x : S) (j : ℕ) : Set ℝ := {t | t ∈ slabS τ j ∧ stt ω t x ≠ none}

open Classical in
/-- **footprint**: `(x,j)` with `x ∈ X` for a vertex in slab `j`, or `x` failed for a positive time in slab `j` -/
def foot (τ : ℝ) (M : ℕ) (ω : Y.Ω) : Finset (S × Fin M) := Finset.univ.filter fun c =>
  (∃ k, c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ c.2) ∨ 0 < volume (Fset τ ω c.1 c.2)

/-! ### Weights -/
/-- `exp(-∫A)` over failed pieces, with the slope: failed pieces carry `e^{μ∫q}` -/
def decay (μ β : ℝ) (ω : Y.Ω) : ℝ := Real.exp (-∫ t in (0:ℝ)..β, ∑ x, (stt ω t x).elim 0 fun l => Y.en l - μ * Y.q l)
/-- internal sign exponent of vertex `k`: (A19) with the parities of the failed sites of `ω` itself -/
def sgnv (ω : Y.Ω) (k : Fin ω.1.1) : ZMod 2 := ∑ x ∈ Y.X (ω.1.2.1 k).1, (Y.par ((ω.1.2.1 k).2.2 x) + Y.par ((ω.1.2.1 k).2.1 x)) *
  ∑ y ∈ Finset.univ.filter (fun y => y ∉ Y.X (ω.1.2.1 k).1 ∧ y < x), (stk ω.1.2.1 ω.1.2.2 k y).elim 0 Y.par
def sg (a : ZMod 2) : ℂ := if a = 0 then 1 else -1
def entry (h : ℂ) (v : Y.V) : ℂ := Y.m0 v.1 v.2.2 v.2.1 + h * Y.m1 v.1 v.2.2 v.2.1
/-- **signed weight** -/
def sw (h : ℂ) (μ β : ℝ) (ω : Y.Ω) : ℂ := (∏ k, sg (sgnv ω k) * entry h (ω.1.2.1 k)) * decay μ β ω
/-- **`|w|_jet`**: "An entry `a+a'h` is replaced by `|a|+|a'|`" -/
def jet (μ β : ℝ) (ω : Y.Ω) : ℝ := (∏ k, (‖Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖ + ‖Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1‖)) * decay μ β ω

variable (Y) in
/-- **`ν_Z`** (l. 367), `β = Mτ`: "footprint exactly `Z` (connected or not)" -/
def nu (μ τ : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) : Measure Y.Ω :=
  ((Y.ref (M*τ)).restrict {ω | Valid true ω ∧ foot τ M ω = Z}).withDensity fun ω => ENNReal.ofReal (jet μ (M*τ) ω)

/-! ### First facts -/
theorem jet_nonneg (μ β : ℝ) (ω : Y.Ω) : 0 ≤ jet μ β ω := by unfold jet decay; positivity
theorem norm_sg (a : ZMod 2) : ‖sg a‖ = 1 := by unfold sg; split_ifs <;> simp

/-- l. 417: `|w| ≤ |w|_jet` for `|h| ≤ 1`. -/
theorem sw_le_jet {h : ℂ} (hh : ‖h‖ ≤ 1) (μ β : ℝ) (ω : Y.Ω) : ‖sw h μ β ω‖ ≤ jet μ β ω := by
  unfold sw jet
  have hd : 0 ≤ decay μ β ω := by unfold decay; positivity
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hd]
  refine mul_le_mul_of_nonneg_right ?_ hd
  rw [norm_prod]
  refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
  rw [norm_mul, norm_sg, one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have := mul_le_of_le_one_left (norm_nonneg (Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1)) hh
  linarith

/-- **A.10(4)** at the level of the weights: `m0` real and `m1` imaginary (Lemma A.5(5)) give `w(-h̄) = conj w(h)`. -/
theorem sw_conj (h0 : ∀ i β α, (Y.m0 i β α).im = 0) (h1 : ∀ i β α, (Y.m1 i β α).re = 0) (h : ℂ) (μ β : ℝ) (ω : Y.Ω) :
    sw (-(starRingEnd ℂ h)) μ β ω = starRingEnd ℂ (sw h μ β ω) := by
  unfold sw
  rw [map_mul, Complex.conj_ofReal, map_prod]; congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [map_mul]
  have e1 : starRingEnd ℂ (sg (sgnv ω k)) = sg (sgnv ω k) := by unfold sg; split_ifs <;> simp
  rw [e1]; congr 1; unfold entry
  rw [map_add, map_mul]
  have e2 : starRingEnd ℂ (Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1) = Y.m0 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 :=
    Complex.conj_eq_iff_im.2 (h0 _ _ _)
  have e3 : starRingEnd ℂ (Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1) = -Y.m1 (ω.1.2.1 k).1 (ω.1.2.1 k).2.2 (ω.1.2.1 k).2.1 :=
    Complex.ext (by simp [h1]) (by simp)
  rw [e2, e3]; ring

theorem lt_Nt {n : ℕ} {u : Fin n → ℝ} (hu : StrictMono u) (t : ℝ) (i : Fin n) : (i:ℕ) < Nt u t ↔ u i ≤ t := by
  unfold Nt
  constructor
  · intro h; by_contra hc; push_neg at hc
    have : (Finset.univ.filter fun k => u k ≤ t) ⊆ Finset.Iio i := fun k hk => by
      rw [Finset.mem_Iio]; by_contra h2; push_neg at h2
      exact absurd (Finset.mem_filter.1 hk).2 (not_le.2 (hc.trans_le (hu.monotone h2)))
    have := Finset.card_le_card this; rw [Fin.card_Iio] at this; omega
  · intro h
    have : Finset.Iic i ⊆ (Finset.univ.filter fun k => u k ≤ t) := fun k hk =>
      Finset.mem_filter.2 ⟨Finset.mem_univ _, (hu.monotone (Finset.mem_Iic.1 hk)).trans h⟩
    have := Finset.card_le_card this; rw [Fin.card_Iic] at this; omega

theorem stk_const {n : ℕ} (v : Fin n → Y.V) (η₀ : S → Option Y.Λ) (x : S) {k k' : ℕ} (hk : k ≤ k')
    (h : ∀ i : Fin n, k ≤ i → (i:ℕ) < k' → x ∉ Y.X (v i).1) : stk v η₀ k' x = stk v η₀ k x := by
  induction k', hk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [← ih fun i h1 h2 => h i h1 (by omega)]
    show (if h : m < n then _ else _) = _
    split_ifs with h1 h2
    · exact absurd h2 (h ⟨m, h1⟩ hm (by simp))
    · rfl
    · rfl

theorem Nt_mono {n : ℕ} (u : Fin n → ℝ) {s t : ℝ} (h : s ≤ t) : Nt u s ≤ Nt u t :=
  Finset.card_le_card fun _ hk => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hk).2.trans h⟩

/-- a site not touched in slab `j` has a constant failed label there: "the site is failed during the whole slab" (l. 375) -/
theorem untouched {ω : Y.Ω} (hu : StrictMono ω.2) {τ : ℝ} {x : S} {j : ℕ} (h : ∀ k, x ∈ Y.X (ω.1.2.1 k).1 → ω.2 k ∉ slabS τ j)
    {s t : ℝ} (hs : s ∈ slabS τ j) (ht : t ∈ slabS τ j) : stt ω s x = stt ω t x := by
  have key : ∀ s t, s ∈ slabS τ j → t ∈ slabS τ j → s ≤ t → stt ω t x = stt ω s x := fun s t hs ht hst => by
    refine stk_const _ _ x (Nt_mono _ hst) fun i h1 h2 hx => h i hx ⟨?_, ?_⟩
    · have := mt (lt_Nt hu s i).2 (not_lt.2 h1); push_neg at this; exact hs.1.trans this.le
    · exact ((lt_Nt hu t i).1 h2).trans_lt ht.2
  rcases le_total s t with h | h
  · exact (key s t hs ht h).symm
  · exact key t s ht hs h

/-- failed-site count as a function of time takes finitely many values; it is measurable -/
theorem stt_meas (ω : Y.Ω) (f : (S → Option Y.Λ) → ℝ) : Measurable fun t => f (stt ω t) := by
  have h1 : Measurable fun t => Nt ω.2 t := by
    have : Monotone fun t => Nt ω.2 t := fun _ _ h => Nt_mono _ h
    exact this.measurable
  exact (measurable_from_top (f := fun k : ℕ => f (stk ω.1.2.1 ω.1.2.2 k))).comp h1

theorem slab_union {τ : ℝ} (hτ : 0 < τ) (M : ℕ) (f : ℝ → ℝ) (hf : ∀ a b, IntervalIntegrable f volume a b) :
    ∫ t in (0:ℝ)..(M*τ), f t = ∑ j ∈ Finset.range M, ∫ t in (j*τ)..((j+1)*τ), f t := by
  have := intervalIntegral.sum_integral_adjacent_intervals (f := f) (μ := volume) (a := fun k : ℕ => (k:ℝ)*τ) (n := M) fun k _ => hf _ _
  simp only [Nat.cast_zero, zero_mul, Nat.cast_add, Nat.cast_one] at this
  exact this.symm

/-- **(A23)**: `|Z| ≤ 2 d_tot + T_f/τ`. -/
theorem A23 {τ : ℝ} (hτ : 0 < τ) {M : ℕ} {ω : Y.Ω} (hu : StrictMono ω.2) (hX : ∀ i, (Y.X i).card ≤ Y.deg i + 1) (hd : ∀ i, 1 ≤ Y.deg i) :
    ((foot τ M ω).card : ℝ) ≤ 2 * dtot ω + Tfail (M*τ) ω / τ := by
  classical
  -- touched cells
  set A : Finset (S × Fin M) := Finset.univ.filter fun c => ∃ k, c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ c.2 with hA
  set F := foot τ M ω \ A with hF
  have h1 : (A.card : ℝ) ≤ 2 * dtot ω := by
    have uniq : ∀ (t : ℝ) (j j' : Fin M), t ∈ slabS τ j → t ∈ slabS τ j' → j = j' := fun t j j' h h' => by
      have a1 : (j:ℝ) < j' + 1 := lt_of_mul_lt_mul_right (h.1.trans_lt h'.2) hτ.le
      have a2 : (j':ℝ) < j + 1 := lt_of_mul_lt_mul_right (h'.1.trans_lt h.2) hτ.le
      have a3 : (j:ℕ) < j' + 1 := by exact_mod_cast a1
      have a4 : (j':ℕ) < j + 1 := by exact_mod_cast a2
      exact Fin.ext (by omega)
    have hsub : A ⊆ Finset.univ.biUnion fun k : Fin ω.1.1 => Finset.univ.filter fun c : S × Fin M => c.1 ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ c.2 := by
      intro c hc; obtain ⟨k, hk⟩ := (Finset.mem_filter.1 hc).2
      exact Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩⟩
    have h2 : A.card ≤ ∑ k, 2 * Y.deg (ω.1.2.1 k).1 := by
      refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun k _ => ?_))
      refine le_trans (Finset.card_le_card_of_injOn Prod.fst (t := Y.X (ω.1.2.1 k).1) (fun c hc => (Finset.mem_filter.1 hc).2.1) ?_) ?_
      · intro a ha b hb hab
        exact Prod.ext hab (uniq _ _ _ (Finset.mem_filter.1 ha).2.2 (Finset.mem_filter.1 hb).2.2)
      · have := hX (ω.1.2.1 k).1; have := hd (ω.1.2.1 k).1; omega
    rw [← Finset.mul_sum] at h2
    unfold dtot; exact_mod_cast h2
  -- untouched cells are failed for the whole slab
  have h3 : (F.card : ℝ) * τ ≤ Tfail (M*τ) ω := by
    have hfail : ∀ c ∈ F, ∀ t ∈ slabS τ c.2, stt ω t c.1 ≠ none := fun c hc t ht => by
      obtain ⟨hc1, hc2⟩ := Finset.mem_sdiff.1 hc
      have hn : ∀ k, c.1 ∈ Y.X (ω.1.2.1 k).1 → ω.2 k ∉ slabS τ c.2 := fun k hk hk' =>
        hc2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, k, hk, hk'⟩)
      have hpos : 0 < volume (Fset τ ω c.1 c.2) := by
        rcases (Finset.mem_filter.1 hc1).2 with ⟨k, hk, hk'⟩ | h
        · exact absurd hk' (hn k hk)
        · exact h
      obtain ⟨s, hs⟩ := nonempty_of_measure_ne_zero hpos.ne'
      rw [← untouched hu hn hs.1 ht]; exact hs.2
    have hint : ∀ a b, IntervalIntegrable (fun t => ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) volume a b := fun a b => by
      refine (intervalIntegrable_const (c := (Fintype.card S : ℝ))).mono_fun
        (stt_meas ω fun η => ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      simp only [Real.norm_natCast]; exact_mod_cast Finset.card_le_univ _
    unfold Tfail
    rw [slab_union hτ M _ hint]
    have h4 : (F.card : ℝ) * τ = ∑ j : Fin M, ((F.filter fun c => c.2 = j).card : ℝ) * τ := by
      rw [← Finset.sum_mul]; congr 1
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)
    rw [h4, ← Fin.sum_univ_eq_sum_range (fun j : ℕ => ∫ t in (j*τ)..((j+1)*τ), ((Finset.univ.filter fun x => stt ω t x ≠ none).card : ℝ)) M]
    refine Finset.sum_le_sum fun j _ => ?_
    have hle : (j:ℝ)*τ ≤ ((j:ℝ)+1)*τ := by nlinarith
    have h5 : ((F.filter fun c => c.2 = j).card : ℝ) * τ = ∫ _t in ((j:ℝ)*τ)..(((j:ℝ)+1)*τ), ((F.filter fun c => c.2 = j).card : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [h5]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hle (intervalIntegrable_const) (hint _ _) fun t ht => ?_
    have : (F.filter fun c => c.2 = j).card ≤ (Finset.univ.filter fun x => stt ω t x ≠ none).card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun c hc => ?_) fun a ha b hb hab => ?_
      · obtain ⟨h6, h7⟩ := Finset.mem_filter.1 hc
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hfail c h6 t (by rw [h7]; exact ⟨ht.1.le, ht.2⟩)⟩
      · exact Prod.ext hab ((Finset.mem_filter.1 ha).2.trans (Finset.mem_filter.1 hb).2.symm)
    exact_mod_cast this
  have h6 : (foot τ M ω).card ≤ A.card + F.card := by
    rw [hF]; have := Finset.card_le_card (show foot τ M ω ⊆ A ∪ (foot τ M ω \ A) by intro c hc; by_cases h : c ∈ A <;> simp [h, hc])
    exact this.trans (Finset.card_union_le _ _)
  have h7 : (F.card : ℝ) ≤ Tfail (M*τ) ω / τ := by rwa [le_div_iff₀ hτ]
  have h8 : ((foot τ M ω).card : ℝ) ≤ A.card + F.card := by exact_mod_cast h6
  linarith

#print axioms A23
#print axioms sw_le_jet
#print axioms sw_conj
end FH.AR
