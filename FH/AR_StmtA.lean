/-
FH.AR_StmtA: Lemma A.7 (A20), Lemma A.8 (A22), the input book (A27) and Lemma A.10(1),(2),(4),(5) of the working text.md (l. 345-420) on the
marked configurations of FH.AR_Marked. A.7 and A.8 are statements; of A.10 the parts (2), (4), the counts of (5), the geometry of `S_Z` and the
one-component identity of (1) are proved. 
-/
import FH.AR_Marked
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas

noncomputable section
set_option linter.unusedSectionVars false
namespace FH.AR
open MeasureTheory Filter Topology Matrix FH.A FH.A.Hist
open scoped ENNReal

variable {S : Type} [Fintype S] [LinearOrder S] (Y : Sys S)

/-! ## The generator with its signs -/
/-- restriction to `X`, `e` outside -/
def std (X : Finset S) (α : S → Y.Λ) : S → Y.Λ := fun x => if x ∈ X then α x else Y.e
/-- full matrix element of a letter with local entries `m` on `X`: Lemma A.6, (A19) -/
def fullM (X : Finset S) (m : (S → Y.Λ) → (S → Y.Λ) → ℂ) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α =>
  if ∀ x, x ∉ X → β x = α x then
    sg (∑ x ∈ X, (Y.par (β x) + Y.par (α x)) * ∑ y ∈ Finset.univ.filter (fun y => y ∉ X ∧ y < x), Y.par (α y)) * m (std Y X β) (std Y X α)
  else 0
/-- ordinary part `Σ_b C_b(h)` -/
def ordM (h : ℂ) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α =>
  ∑ b, if ∀ z, z ≠ (Y.ends b).1 → z ≠ (Y.ends b).2 → β z = α z then
    Y.C b h (β (Y.ends b).1) (β (Y.ends b).2) (α (Y.ends b).1) (α (Y.ends b).2) else 0
/-- `G = -𝖧(h) + μ(Q⁽¹⁾+Q⁽²⁾)` in the product site basis: (A16) with Remark (a) -/
def IsGen (h : ℂ) (μ : ℝ) (G : Matrix (S → Y.Λ) (S → Y.Λ) ℂ) : Prop := ∃ R, HasSum (fun i => fullM Y (Y.X i) fun β α => Y.m0 i β α + h * Y.m1 i β α) R ∧
  G = -(diagonal fun α => ((∑ x, (Y.en (α x) - μ * Y.q (α x)) : ℝ) : ℂ)) + ordM Y h + R

/-- What A.7 uses of A.5. `nbr` = neighbouring sites. -/
structure Sys.OK (nbr : S → S → Prop) : Prop where
  conn : ∀ i, CConn nbr (Y.X i)
  card : ∀ i, (Y.X i).card ≤ Y.deg i + 1
  deg1 : ∀ i, 1 ≤ Y.deg i
  even : ∀ i β α, (Y.m0 i β α ≠ 0 ∨ Y.m1 i β α ≠ 0) → ∑ x ∈ Y.X i, Y.par (β x) = ∑ x ∈ Y.X i, Y.par (α x)
  abs : Summable fun i => ∑ β, ∑ α, (‖Y.m0 i β α‖ + ‖Y.m1 i β α‖)
  bond : ∀ b, (Y.ends b).1 ≠ (Y.ends b).2 ∧ nbr (Y.ends b).1 (Y.ends b).2
  /-- `C = PCP`: "no ordinary move touches a site while it is failed" -/
  ord : ∀ b h i' j' i j, Y.C b h i' j' i j ≠ 0 → Y.succ i' = true ∧ Y.succ j' = true ∧ Y.succ i = true ∧ Y.succ j = true

/-! ## The ordinary integral `𝒲_h` (l. 347) -/
/-- the sum over all numbers, ordered times and labels of ordinary moves during a time `t` without vertices, successful sites carrying
`e^{μ∫n}`. By `Sys.OK.ord` failed sites do not move. By `event_expansion` it is the entry of an exponential. -/
def Kord (h : ℂ) (μ t : ℝ) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α =>
  ∑' n, ∫ u in Simp n t, ∑ γ : Fin (n+1) → (S → Y.Λ), if γ 0 = α ∧ γ (Fin.last n) = β then
    wt (fun κ => -(μ * ∑ x ∈ Finset.univ.filter (fun x => Y.succ (κ x) = true), Y.q (κ x))) (ordM Y h) n u γ t else 0
variable {Y}
/-- at a vertex the labels jump from the input to the output labels -/
def port (v : Y.V) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α =>
  if (∀ x ∈ Y.X v.1, α x = v.2.1 x ∧ β x = v.2.2 x) ∧ ∀ x, x ∉ Y.X v.1 → β x = α x then 1 else 0
/-- time of the `k`-th vertex, `0` before the first, `β` after the last -/
def tmb (β : ℝ) (ω : Y.Ω) : ℕ → ℝ
  | 0 => 0
  | k+1 => if h : k < ω.1.1 then ω.2 ⟨k, h⟩ else β
/-- ordinary evolution through the vertices -/
def chain (h : ℂ) (μ β : ℝ) (ω : Y.Ω) : ℕ → Matrix (S → Y.Λ) (S → Y.Λ) ℂ
  | 0 => Kord Y h μ (tmb β ω 1)
  | k+1 => if hk : k < ω.1.1 then Kord Y h μ (tmb β ω (k+2) - tmb β ω (k+1)) * port (ω.1.2.1 ⟨k, hk⟩) * chain h μ β ω k else chain h μ β ω k
/-- `𝒲_h`, periodic in time, with a diagonal insertion `F` at time `0` -/
def Wper (h : ℂ) (μ β : ℝ) (F : (S → Y.Λ) → ℂ) (ω : Y.Ω) : ℂ :=
  ∑ α, if (fun x => mask (α x)) = ω.1.2.2 then F α * chain h μ β ω ω.1.1 α α else 0
/-- `𝒲_h` between two vectors -/
def Wopen (h : ℂ) (μ β : ℝ) (β' α' : S → Y.Λ) (ω : Y.Ω) : ℂ := chain h μ β ω ω.1.1 β' α'

/-! ## Families -/
/-- the union of a family of configurations -/
def IsMerge {n : ℕ} (ωs : Fin n → Y.Ω) (ω : Y.Ω) : Prop :=
  StrictMono ω.2 ∧ (∃ f : (Σ i, Fin (ωs i).1.1) ≃ Fin ω.1.1, ∀ p, ω.2 (f p) = (ωs p.1).2 p.2 ∧ ω.1.2.1 (f p) = (ωs p.1).1.2.1 p.2) ∧
  ∀ x, (∀ i l, (ωs i).1.2.2 x = some l → ω.1.2.2 x = some l) ∧ ((∀ i, (ωs i).1.2.2 x = none) → ω.1.2.2 x = none)
open Classical in
def onMerge {n : ℕ} (W : Y.Ω → ℂ) (ωs : Fin n → Y.Ω) : ℂ := if h : ∃ ω, IsMerge ωs ω then W h.choose else 0

/-- neighbouring cells (l. 341), periodic in time or not -/
def cadj (nbr : S → S → Prop) (M : ℕ) (per : Bool) (a b : S × Fin M) : Prop :=
  (a.2 = b.2 ∧ nbr a.1 b.1) ∨ (a.1 = b.1 ∧ ((a.2:ℕ) + 1 = b.2 ∨ (b.2:ℕ) + 1 = a.2 ∨
    (per = true ∧ (((a.2:ℕ) = 0 ∧ (b.2:ℕ) + 1 = M) ∨ ((b.2:ℕ) = 0 ∧ (a.2:ℕ) + 1 = M)))))
/-- "connected, pairwise disjoint and nonadjacent footprints" -/
def Fam' (nbr : S → S → Prop) (τ : ℝ) (M : ℕ) (per : Bool) {n : ℕ} (ωs : Fin n → Y.Ω) : Prop :=
  (∀ i, Valid per (ωs i) ∧ CConn (cadj nbr M per) (foot τ M (ωs i))) ∧
  ∀ i j, i ≠ j → Disjoint (foot τ M (ωs i)) (foot τ M (ωs j)) ∧ ∀ a ∈ foot τ M (ωs i), ∀ b ∈ foot τ M (ωs j), ¬ cadj nbr M per a b
open Classical in
/-- integrand of (A20) -/
def famI (nbr : S → S → Prop) (h : ℂ) (μ τ : ℝ) (M : ℕ) (per : Bool) (W : Y.Ω → ℂ) (n : ℕ) (ωs : Fin n → Y.Ω) : ℂ :=
  if Fam' nbr τ M per ωs then (∏ i, sw h μ (M*τ) (ωs i)) * onMerge W ωs else 0

variable (Y) in
/-- the right side of (A20): "the sum/integral over unordered families, `n ≥ 0`"; `1/n!` for ordered ones. Absolute convergence is part of it. -/
def FamSum (nbr : S → S → Prop) (h : ℂ) (μ τ : ℝ) (M : ℕ) (per : Bool) (W : Y.Ω → ℂ) (T : ℂ) : Prop :=
  (∀ n, Integrable (famI nbr h μ τ M per W n) (Measure.pi fun _ : Fin n => Y.ref (M*τ))) ∧
  (Summable fun n : ℕ => (n.factorial : ℝ)⁻¹ * ∫ ωs, ‖famI nbr h μ τ M per W n ωs‖ ∂(Measure.pi fun _ : Fin n => Y.ref (M*τ))) ∧
  HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * ∫ ωs, famI nbr h μ τ M per W n ωs ∂(Measure.pi fun _ : Fin n => Y.ref (M*τ))) T

variable (Y) in
/-- **Lemma A.7**, `β = Mτ`, `M ≥ 2`, `|h| ≤ 1`, slope `μ`. First part: the trace, with any diagonal insertion at time 0 (total doubled
counts, `𝒮`, `(1+𝒮)/2` are cases; for conserved ones the time does not matter). Second part: matrix elements between successful vectors. -/
def A_7 (nbr : S → S → Prop) : Prop := (∀ x y, nbr x y → nbr y x) → Y.OK nbr → ∀ (τ : ℝ) (M : ℕ), 0 < τ → 2 ≤ M → ∀ (h : ℂ) (μ : ℝ), ‖h‖ ≤ 1 →
  ∀ G E, IsGen Y h μ G → IsExp (((M*τ : ℝ) : ℂ) • G) E →
    (∀ F : (S → Y.Λ) → ℂ, FamSum Y nbr h μ τ M true (Wper h μ (M*τ) F) (∑ α, F α * E α α)) ∧
    ∀ β' α', (∀ x, Y.succ (β' x) = true) → (∀ x, Y.succ (α' x) = true) → FamSum Y nbr h μ τ M false (Wopen h μ (M*τ) β' α') (E β' α')

/-! ## Lemma A.8 -/
/-- the letters as local matrices -/
def locM (i : Y.ι) (m : (S → Y.Λ) → (S → Y.Λ) → ℂ) : Matrix (S → Y.Λ) (S → Y.Λ) ℂ := fun β α =>
  if std Y (Y.X i) β = β ∧ std Y (Y.X i) α = α then m β α else 0

variable (Y) in
/-- What A.8 uses of A.5(1),(3),(4): number of labels, gap, sandwich of the `D` letters, incident norms. `gt = g/t`. -/
structure LetterBd (ε gt : ℝ) : Prop where
  labels : Fintype.card Y.Λ ≤ 2^16 ∧ (Finset.univ.filter fun l : Y.Λ => Y.succ l = true).card = 4
  gap : ∀ l, Y.succ l = false → gt ≤ Y.en l
  sand : ∀ i, Y.deg i ≤ 2 → ∀ β α, (Y.m0 i β α ≠ 0 ∨ Y.m1 i β α ≠ 0) → (∃ x ∈ Y.X i, Y.succ (α x) = false) ∧ ∃ x ∈ Y.X i, Y.succ (β x) = false
  norms : ∃ c c' : Y.ι → ℝ, (∀ i, OpLe (locM i (Y.m0 i)) (c i) ∧ OpLe (locM i (Y.m1 i)) (c' i)) ∧
    ∀ (x : S) (I : Finset Y.ι), (∀ i ∈ I, x ∈ Y.X i) →
      ((∀ i ∈ I, Y.deg i = 1) → ∑ i ∈ I, (c i + c' i) ≤ Num.Dc1 / ε) ∧ ((∀ i ∈ I, Y.deg i = 2) → ∑ i ∈ I, (c i + c' i) ≤ Num.Dc2) ∧
      ∀ d, 3 ≤ d → (∀ i ∈ I, Y.deg i = d) → ∑ i ∈ I, (c i + c' i) ≤ Num.CV^d * ε^((d:ℤ)-2)

theorem Tfail_nonneg {β : ℝ} (hβ : 0 ≤ β) (ω : Y.Ω) : 0 ≤ Tfail β ω :=
  intervalIntegral.integral_nonneg hβ fun _ _ => Nat.cast_nonneg _

/-- `ν_Z` as a `Foot` of A_Hist, so that `A22`, `A_9` there apply -/
def mkFoot (μ : ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (M : ℕ) (Z : Finset (S × Fin M)) (hZ : Z.Nonempty) : Foot where
  Ω := Y.Ω
  mΩ := inferInstance
  ν := nu Y μ τ M Z
  d := dtot
  T := Tfail (M*τ)
  n := Z.card
  hT := Tfail_nonneg (by positivity)
  hn := Finset.card_pos.2 hZ

/-- **Lemma A.8** (A22), at slope 0 (the slope is an extra factor, Lemma A.9). "for every nonempty `Z`, every side and every period";
`Z` need not be connected. The sites are any finite set: only the listed properties of the letters are used. -/
def A_8 : Prop := ∀ (S : Type) [Fintype S] [LinearOrder S] (Y : Sys S) (nbr : S → S → Prop), Y.OK nbr → ∀ g τ ε : ℝ, ∀ hτ : 0 < τ, 0 < ε → ε < 1 →
  LetterBd Y ε (g/ε^2) → Num.A21 g τ ε → ∀ M : ℕ, 2 ≤ M → ∀ (Z : Finset (S × Fin M)) (hZ : Z.Nonempty),
    A22 (mkFoot (Y := Y) 0 hτ.le M Z hZ) Num.α (Real.log (1/ε)) (g/ε^2)

/-! ## Measurability of the weights -/
theorem Nt_meas2 (n : ℕ) : Measurable fun p : (Fin n → ℝ) × ℝ => Nt p.1 p.2 := by
  unfold Nt; simp only [Finset.card_filter]
  refine Finset.measurable_sum _ fun k _ => ?_
  refine Measurable.ite (measurableSet_le ((measurable_pi_apply k).comp measurable_fst) measurable_snd) measurable_const measurable_const

theorem meas_sigma {γ : Type*} [MeasurableSpace γ] {f : Y.Ω → γ} (h : ∀ c, Measurable fun u : Fin c.1 → ℝ => f ⟨c, u⟩) : Measurable f :=
  fun _ hs => MeasurableSpace.measurableSet_iInf.2 fun c => h c hs

theorem int_meas {β : ℝ} (hβ : 0 ≤ β) (f : (S → Option Y.Λ) → ℝ) : Measurable fun ω : Y.Ω => ∫ t in (0:ℝ)..β, f (stt ω t) := by
  refine meas_sigma fun c => ?_
  simp only [intervalIntegral.integral_of_le hβ]
  have h1 : Measurable fun p : (Fin c.1 → ℝ) × ℝ => f (stk c.2.1 c.2.2 (Nt p.1 p.2)) :=
    (measurable_from_top (f := fun k : ℕ => f (stk c.2.1 c.2.2 k))).comp (Nt_meas2 c.1)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 β))).measurable

theorem disc_meas {γ : Type*} [MeasurableSpace γ] (f : Y.Disc → γ) : Measurable fun ω : Y.Ω => f ω.1 := meas_sigma fun c => (measurable_const : Measurable fun _ : Fin c.1 → ℝ => f c)

theorem decay_meas (μ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : Measurable fun ω : Y.Ω => decay μ β ω :=
  Real.measurable_exp.comp (int_meas hβ fun η => ∑ x, (η x).elim 0 fun l => Y.en l - μ * Y.q l).neg
theorem jet_meas (μ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : Measurable fun ω : Y.Ω => jet μ β ω :=
  (disc_meas fun c : Y.Disc => ∏ k, (‖Y.m0 (c.2.1 k).1 (c.2.1 k).2.2 (c.2.1 k).2.1‖ + ‖Y.m1 (c.2.1 k).1 (c.2.1 k).2.2 (c.2.1 k).2.1‖)).mul (decay_meas μ hβ)
theorem Tfail_meas {β : ℝ} (hβ : 0 ≤ β) : Measurable fun ω : Y.Ω => Tfail β ω :=
  int_meas hβ fun η => ((Finset.univ.filter fun x => η x ≠ none).card : ℝ)

/-! ## The input book (A24)-(A27) -/
/-- (A24) `k_Z = ⌈C_*(d_tot + T_f/τ)⌉ + |Z|` -/
def kZ (Cs τ : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) (ω : Y.Ω) : ℝ := (⌈Cs * (dtot ω + Tfail (M*τ) ω / τ)⌉ : ℝ) + Z.card
/-- `e^{κk_Z + gT_f/(16t)}`, `gt = g/t` -/
def tilt (κ Cs τ gt : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) (ω : Y.Ω) : ℝ := Real.exp (κ * kZ Cs τ M Z ω + gt * Tfail (M*τ) ω / 16)
variable (Y) in
/-- (A25) -/
def GamZ (μ κ Cs τ gt : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) : ℝ≥0∞ := ∫⁻ ω, ENNReal.ofReal (tilt κ Cs τ gt M Z ω) ∂(nu Y μ τ M Z)
variable (Y) in
/-- **`π_Z`** (A27); it does not depend on `h`, on ordinary paths or on other components. (The fair bit `χ_Z` is omitted: no coefficient depends on it.) -/
def piZ (μ κ Cs τ gt : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) : Measure Y.Ω :=
  (nu Y μ τ M Z).withDensity fun ω => (GamZ Y μ κ Cs τ gt M Z)⁻¹ * ENNReal.ofReal (tilt κ Cs τ gt M Z ω)
/-- **`f_Z`** (A27) without the veto (which is inside `𝒲_h` here); `0/0 = 0` -/
def fZ (h : ℂ) (μ κ Cs τ gt : ℝ) (M : ℕ) (Z : Finset (S × Fin M)) (ω : Y.Ω) : ℂ :=
  ((GamZ Y μ κ Cs τ gt M Z).toReal : ℂ) * ((tilt κ Cs τ gt M Z ω)⁻¹ : ℝ) * (sw h μ (M*τ) ω / jet μ (M*τ) ω)

variable {μ κ Cs τ gt : ℝ} {M : ℕ} {Z : Finset (S × Fin M)}
theorem tilt_pos (ω : Y.Ω) : 0 < tilt κ Cs τ gt M Z ω := Real.exp_pos _
theorem tilt_meas (hτ : 0 ≤ τ) : Measurable fun ω : Y.Ω => tilt κ Cs τ gt M Z ω := by
  have hT := Tfail_meas (Y := Y) (β := M*τ) (by positivity)
  have hd : Measurable fun ω : Y.Ω => (dtot ω : ℝ) := disc_meas fun c : Y.Disc => ((∑ k, Y.deg (c.2.1 k).1 : ℕ) : ℝ)
  unfold tilt kZ
  refine Real.measurable_exp.comp (((Measurable.add ?_ measurable_const).const_mul κ).add ((hT.const_mul gt).div_const 16))
  have hc : Measurable fun x : ℝ => (⌈x⌉ : ℝ) := Monotone.measurable fun a b h => by exact_mod_cast Int.ceil_mono h
  exact hc.comp ((hd.add (hT.div_const τ)).const_mul Cs)

/-- `π_Z` is a probability measure when `0 < Γ_Z < ∞` ("as are `Z` with `Γ_Z = 0`" omitted) -/
theorem piZ_prob (h0 : GamZ Y μ κ Cs τ gt M Z ≠ 0) (h1 : GamZ Y μ κ Cs τ gt M Z ≠ ⊤) : piZ Y μ κ Cs τ gt M Z Set.univ = 1 := by
  unfold piZ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 h0)]
  exact ENNReal.inv_mul_cancel h0 h1

/-- **A.10(2)**: `‖f_Z‖ ≤ Γ_Z e^{-κ k_Z}` pointwise for `|h| ≤ 1`. -/
theorem A_10_2 {h : ℂ} (hh : ‖h‖ ≤ 1) (hgt : 0 ≤ gt) (hτ : 0 ≤ τ) (ω : Y.Ω) :
    ‖fZ h μ κ Cs τ gt M Z ω‖ ≤ (GamZ Y μ κ Cs τ gt M Z).toReal * Real.exp (-(κ * kZ Cs τ M Z ω)) := by
  unfold fZ
  have hT := Tfail_nonneg (Y := Y) (β := M*τ) (by positivity) ω
  have h1 : ‖sw h μ (M*τ) ω / (jet μ (M*τ) ω : ℂ)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (jet_nonneg _ _ _)]
    exact div_le_one_of_le₀ (sw_le_jet hh _ _ _) (jet_nonneg _ _ _)
  have h2 : (tilt κ Cs τ gt M Z ω)⁻¹ ≤ Real.exp (-(κ * kZ Cs τ M Z ω)) := by
    unfold tilt; rw [← Real.exp_neg]; refine Real.exp_le_exp.2 ?_
    have : 0 ≤ gt * Tfail (M*τ) ω / 16 := by positivity
    linarith
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, Real.norm_of_nonneg (inv_nonneg.2 (tilt_pos ω).le)]
  calc _ ≤ (GamZ Y μ κ Cs τ gt M Z).toReal * (tilt κ Cs τ gt M Z ω)⁻¹ * 1 := by
        gcongr; exact mul_nonneg ENNReal.toReal_nonneg (inv_nonneg.2 (tilt_pos ω).le)
    _ ≤ _ := by rw [mul_one]; gcongr

/-- **A.10(4)**: `f_Z(-h̄) = conj f_Z(h)`; in particular `f_Z` is real at `h = 0`. -/
theorem A_10_4 (h0 : ∀ i β α, (Y.m0 i β α).im = 0) (h1 : ∀ i β α, (Y.m1 i β α).re = 0) (h : ℂ) (ω : Y.Ω) :
    fZ (-(starRingEnd ℂ h)) μ κ Cs τ gt M Z ω = starRingEnd ℂ (fZ h μ κ Cs τ gt M Z ω) ∧ (fZ 0 μ κ Cs τ gt M Z ω).im = 0 := by
  have key : ∀ h : ℂ, fZ (-(starRingEnd ℂ h)) μ κ Cs τ gt M Z ω = starRingEnd ℂ (fZ h μ κ Cs τ gt M Z ω) := fun h => by
    unfold fZ; rw [sw_conj h0 h1, map_mul, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_ofReal]
  refine ⟨key h, Complex.conj_eq_iff_im.1 ?_⟩
  have := key 0; simp only [map_zero, neg_zero] at this; exact this.symm

/-- **A.10(1), one component**: `∫ f_Z φ dπ_Z` is the integral of `w φ` over the configurations with footprint `Z`, for every `φ` (here `φ`
is the rest of (A20)). Data with `|w|_jet = 0` drop out by themselves, since then `w = 0`. -/
theorem A_10_1_one {h : ℂ} (hh : ‖h‖ ≤ 1) (hτ : 0 ≤ τ) (h0 : GamZ Y μ κ Cs τ gt M Z ≠ 0) (h1 : GamZ Y μ κ Cs τ gt M Z ≠ ⊤) (φ : Y.Ω → ℂ) :
    ∫ ω, fZ h μ κ Cs τ gt M Z ω * φ ω ∂(piZ Y μ κ Cs τ gt M Z) =
      ∫ ω in {ω | Valid true ω ∧ foot τ M ω = Z}, sw h μ (M*τ) ω * φ ω ∂(Y.ref (M*τ)) := by
  have hG : 0 < (GamZ Y μ κ Cs τ gt M Z).toReal := ENNReal.toReal_pos h0 h1
  unfold piZ
  rw [integral_withDensity_eq_integral_toReal_smul ((tilt_meas hτ).ennreal_ofReal.const_mul _)
    (Eventually.of_forall fun ω => ENNReal.mul_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0)) ENNReal.ofReal_lt_top)]
  unfold nu
  rw [integral_withDensity_eq_integral_toReal_smul (jet_meas μ (by positivity)).ennreal_ofReal (Eventually.of_forall fun ω => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (tilt_pos ω).le, ENNReal.toReal_ofReal (jet_nonneg _ _ ω), Complex.real_smul]
  unfold fZ
  have ht := (tilt_pos (κ := κ) (Cs := Cs) (τ := τ) (gt := gt) (M := M) (Z := Z) ω).ne'
  have ht' : ((tilt κ Cs τ gt M Z ω : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hG' : (((GamZ Y μ κ Cs τ gt M Z).toReal : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hG.ne'
  by_cases hj : jet μ (M*τ) ω = 0
  · have : sw h μ (M*τ) ω = 0 := by have := sw_le_jet hh μ (M*τ) ω; rw [hj] at this; exact norm_le_zero_iff.1 this
    rw [hj, this]; simp
  · have hj' : ((jet μ (M*τ) ω : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hj
    push_cast; field_simp

/-! ### `S_Z` -/
/-- `S_Z` = `Z` with the midpoints of all edges of the cell graph incident to `Z`; a midpoint is the unordered pair of its ends -/
def SZ {C : Type} (adj : C → C → Prop) (Z : Finset C) : Set (C ⊕ Set C) :=
  {p | (∃ a ∈ Z, p = Sum.inl a) ∨ ∃ a ∈ Z, ∃ b, adj a b ∧ p = Sum.inr {a, b}}
/-- l. 416: "Two footprints share a cell or are adjacent exactly when `S_Z ∩ S_{Z'} ≠ ∅`". `adj` symmetric. -/
theorem SZ_disjoint {C : Type} {adj : C → C → Prop} (hs : ∀ a b, adj a b → adj b a) (Z Z' : Finset C) :
    Disjoint (SZ adj Z) (SZ adj Z') ↔ Disjoint Z Z' ∧ ∀ a ∈ Z, ∀ b ∈ Z', ¬ adj a b := by
  constructor
  · intro h
    refine ⟨Finset.disjoint_left.2 fun a h1 h2 => Set.disjoint_left.1 h (Or.inl ⟨a, h1, rfl⟩) (Or.inl ⟨a, h2, rfl⟩), fun a h1 b h2 hab => ?_⟩
    exact Set.disjoint_left.1 h (Or.inr ⟨a, h1, b, hab, rfl⟩) (Or.inr ⟨b, h2, a, hs _ _ hab, by rw [Set.pair_comm]⟩)
  · rintro ⟨h1, h2⟩
    refine Set.disjoint_left.2 fun p hp hp' => ?_
    rcases hp with ⟨a, ha, rfl⟩ | ⟨a, ha, b, hab, rfl⟩
    · rcases hp' with ⟨a', ha', h⟩ | ⟨_, _, _, _, h⟩
      · cases h; exact Finset.disjoint_left.1 h1 ha ha'
      · cases h
    · rcases hp' with ⟨_, _, h⟩ | ⟨a', ha', b', hab', h⟩
      · cases h
      · have h3 := Sum.inr.inj h
        rcases Set.pair_eq_pair_iff.1 h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.disjoint_left.1 h1 ha ha'
        · exact h2 _ ha _ ha' hab

open Classical in
variable (Y) in
/-- **A.10(1)**: (A20) as a sum over families of connected `Z_i` with disjoint `S_{Z_i}` of `∫∏dπ_{Z_i}∏f_{Z_i}` against the ordinary integral.
All slopes are inside `f` and `𝒲`. -/
def A_10_1 (nbr : S → S → Prop) : Prop := (∀ x y, nbr x y → nbr y x) → Y.OK nbr → ∀ (τ gt κ Cs μ : ℝ) (M : ℕ), 0 < τ → 2 ≤ M → 0 < κ → 0 < Cs → 0 ≤ gt →
  (∀ Z : Finset (S × Fin M), Z.Nonempty → GamZ Y μ κ Cs τ gt M Z ≠ ⊤) → ∀ h : ℂ, ‖h‖ ≤ 1 → ∀ G E, IsGen Y h μ G → IsExp (((M*τ : ℝ) : ℂ) • G) E →
  ∀ F : (S → Y.Λ) → ℂ, HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
    ∑ Zs ∈ Finset.univ.filter (fun Zs : Fin n → Finset (S × Fin M) => (∀ i, CConn (cadj nbr M true) (Zs i) ∧ GamZ Y μ κ Cs τ gt M (Zs i) ≠ 0) ∧
        ∀ i j, i ≠ j → Disjoint (SZ (cadj nbr M true) (Zs i)) (SZ (cadj nbr M true) (Zs j))),
      ∫ ωs, (∏ i, fZ h μ κ Cs τ gt M (Zs i) (ωs i)) * onMerge (Wper h μ (M*τ) F) ωs ∂(Measure.pi fun i => piZ Y μ κ Cs τ gt M (Zs i)))
    (∑ α, F α * E α α)

/-! ### A.10(5): the counts -/
/-- **the legs on vertices**: with `Σ_k|c_k| ≤ C(d+1)` at a vertex of degree `d`, the choices of one leg sum to at most `2C d_tot`. -/
theorem vertex_legs {C : ℝ} (hC : 0 ≤ C) (hd : ∀ i, 1 ≤ Y.deg i) (c : Y.V → ℝ) (hc : ∀ v, c v ≤ C * (Y.deg v.1 + 1)) (ω : Y.Ω) :
    ∑ k, c (ω.1.2.1 k) ≤ 2 * C * dtot ω := by
  unfold dtot; push_cast; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => (hc _).trans ?_
  have : (1:ℝ) ≤ Y.deg (ω.1.2.1 k).1 := by exact_mod_cast hd _
  nlinarith

/-- **the legs on failed pieces**: number of cells in which `x` is failed at some time, and number of changes; all cells of the first kind lie in the
footprint. So "supremum at most 6, variation at most 12 times the number of changes" sums to at most `6|Z| + 24 d_tot`. -/
theorem failed_legs (hτ : 0 < τ) {ω : Y.Ω} (hu : StrictMono ω.2) (hX : ∀ i, (Y.X i).card ≤ Y.deg i + 1) (hd : ∀ i, 1 ≤ Y.deg i) :
    (∀ (x : S) (j : Fin M), (∃ t ∈ slabS τ j, stt ω t x ≠ none) → (x, j) ∈ foot τ M ω) ∧
    ∑ k, (Y.X (ω.1.2.1 k).1).card ≤ 2 * dtot ω := by
  classical
  constructor
  · rintro x j ⟨t, ht, hf⟩
    unfold foot; rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    by_cases h : ∃ k, x ∈ Y.X (ω.1.2.1 k).1 ∧ ω.2 k ∈ slabS τ j
    · exact Or.inl h
    · right; push_neg at h
      have : Fset τ ω x j = slabS τ j := by
        ext s; exact ⟨fun h => h.1, fun hs => ⟨hs, by rw [untouched hu h hs ht]; exact hf⟩⟩
      simp only [this, slabS, Real.volume_Ico]
      exact ENNReal.ofReal_pos.2 (by linarith)
  · unfold dtot; rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by have := hX (ω.1.2.1 k).1; have := hd (ω.1.2.1 k).1; omega

/-- **A.10(5), arithmetic**: at most four legs, each costing at most `J` (vertices) or `B` (failed pieces), cost at most `C'(1+k_Z)⁴`, `C'` depending on
the constant `C` of the probes only, for `C_* ≥ 1`. -/
theorem A_10_5 (hτ : 0 < τ) (hCs : 1 ≤ Cs) {C J B : ℝ} (hC : 0 ≤ C) (ω : Y.Ω) (hJ0 : 0 ≤ J) (hB0 : 0 ≤ B) (hJ : J ≤ 2 * C * dtot ω)
    (hB : B ≤ 6 * Z.card + 24 * dtot ω) :
    ∑ m ∈ Finset.range 5, (J + B)^m ≤ 5 * (2*C + 25)^4 * (1 + kZ Cs τ M Z ω)^4 := by
  have hT := Tfail_nonneg (Y := Y) (β := M*τ) (by positivity) ω
  have hk : (dtot ω : ℝ) + Z.card ≤ kZ Cs τ M Z ω := by
    unfold kZ
    have h1 := Int.le_ceil (Cs * (dtot ω + Tfail (M*τ) ω / τ))
    have h2 : 0 ≤ Tfail (M*τ) ω / τ := by positivity
    have h3 : (0:ℝ) ≤ dtot ω := Nat.cast_nonneg _
    nlinarith
  have hd0 : (0:ℝ) ≤ dtot ω := Nat.cast_nonneg _
  have hz0 : (0:ℝ) ≤ Z.card := Nat.cast_nonneg _
  set y := (2*C + 25) * (1 + kZ Cs τ M Z ω)
  have hy : J + B ≤ y := by simp only [y]; nlinarith
  have hy1 : 1 ≤ y := by simp only [y]; nlinarith
  calc _ ≤ ∑ _m ∈ Finset.range 5, y^4 := Finset.sum_le_sum fun m hm => by
        refine (pow_le_pow_left₀ (by positivity) hy m).trans (pow_le_pow_right₀ hy1 ?_)
        have := Finset.mem_range.1 hm; omega
    _ = _ := by simp [y, mul_pow]; ring

/-- the third condition of (A26) follows from the others of (A21), (A26) for `c₂ ≤ 5g/(48t)` -/
theorem A26_third {al lam c₁ c₂ : ℝ} (hτ : 0 < τ) (hc₁ : 0 ≤ c₁) (h1 : 3*al*lam/τ ≤ gt/4) (h2 : κ*Cs + c₁ ≤ al*lam) (h3 : c₂ ≤ 5*gt/48) :
    κ*Cs/τ + c₂ ≤ 3*gt/16 := by
  have h4 : κ*Cs/τ ≤ al*lam/τ := div_le_div_of_nonneg_right (by linarith) hτ.le
  have h5 : 3*al*lam/τ = 3*(al*lam/τ) := by ring
  rw [h5] at h1; linarith

#print axioms piZ_prob
#print axioms A_10_1_one
#print axioms A_10_2
#print axioms A_10_4
#print axioms SZ_disjoint
#print axioms failed_legs
#print axioms A_10_5
end FH.AR
