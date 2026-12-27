/-
FH.D_Stmt1: statements D.14, D.17′, D.17″, D.17, D.18, D.19, D.20, D.21, D.16, D.4, D.3, D.2, D.1, D.6, (GP) of
the working text.md as Props. Nothing is asserted. Each docstring gives the line and every deviation.
Common parameters: `A` = the four assertions of S-prior (arguments, encoded elsewhere); `P₀, c` = everything
fixed before sequences; `Pal` = the palette of Definition D.5. All kernels are at zero field unless a field is shown.
-/
import FH.D_Defs
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (A : PriorPreds) (P₀ : Params) (c : DConst) (Pal : Palette)

/-- `T = a²D³` at `H = ∞` -/
def TR (P : Params) (D : ℝ) : ℝ := aR P D ^ 2 * D ^ 3
/-- `W(s,J) = J²s³ + s^{2+ρ}`, `ρ = 20σ`, (D11) -/
def Wc (P : Params) (s J : ℝ) : ℝ := J ^ 2 * s ^ 3 + s ^ (2 + 20 * P.σ)
/-- `|m_Q|` as a real -/
def mAbs (Q : Box) (lam : Record) : ℝ := |(netCount Q lam : ℝ)|

/-- (B9) -/
def RatesB9 (P : Params) (H Hact : ℝ≥0∞) (D : ℝ) : Prop :=
  (H ≠ ⊤ ∧ ENNReal.ofReal (1 - D ^ (-P.δ)) * H ≤ Hact ∧ Hact ≤ H) ∨ (H = ⊤ ∧ Hact = ⊤)
/-- (B10) -/
def FieldB10 (P : Params) (H : ℝ≥0∞) (D : ℝ) (b : V3_D) : Prop :=
  Real.sqrt (V3_D.sq b) ≤ min (D ^ (-P.γ)) (D ^ (-P.δ) * amp P H D)

/-- **Theorem D.14 (rough lower), (P5)**, line 3326. `h_*` is `c.hstar` (fixed before `h₀`, (D1)).
Deviations: (i) `𝖡 ≤ s` is added: the statement says "every near-cube of nominal side `s ≤ D`", the proof
(line 3356) takes `𝖡 ≤ s`. (ii) `L_*` is uniform over all states with S-prior, as §0.8 item 3 needs
("independent of D along any sequence" is ambiguous). (iii) zero field; all exterior conventions (the text
names none). (iv) the inputs (GP) are not among the hypotheses of the text either. -/
def D_14 : Prop := ∃ L : ℝ, 0 < L ∧ ∀ (S : State) (D : ℝ), StateOk P₀ c S → SPrior_D A c S D →
  ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → Q.s ≤ D →
    ext.fits Q lam → Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q.vol - L * Wc S.P Q.s J) (Zfree S 0 ext Q lam)

/-- the core: planes `2` and `2^k - 2` of level `k` of the virtual cell, side `(1-4ξ)d`, `ξ = 2^{-k}`. -/
def coreBox (Qv : Box) (k : ℕ) (hk : 5 ≤ k) : Box where
  x1 := xplane Qv.ph.o.1 Qv.ph.up1 Qv.x1 (Qv.x1 + Qv.L1) k 2
  x2 := xplane Qv.ph.o.2 Qv.ph.up2 Qv.x2 (Qv.x2 + Qv.L2) k 2
  L1 := (xplane Qv.ph.o.1 Qv.ph.up1 Qv.x1 (Qv.x1 + Qv.L1) k (2 ^ k - 2) -
    xplane Qv.ph.o.1 Qv.ph.up1 Qv.x1 (Qv.x1 + Qv.L1) k 2).toNat
  L2 := (xplane Qv.ph.o.2 Qv.ph.up2 Qv.x2 (Qv.x2 + Qv.L2) k (2 ^ k - 2) -
    xplane Qv.ph.o.2 Qv.ph.up2 Qv.x2 (Qv.x2 + Qv.L2) k 2).toNat
  t0 := tplane Qv k 2
  len := Qv.len * (1 - 4 / 2 ^ k)
  s := Qv.s * (1 - 4 / 2 ^ k)
  ph := Qv.ph
  hlen := by
    have h : (32 : ℝ) ≤ 2 ^ k := by
      calc (32 : ℝ) = 2 ^ 5 := by norm_num
        _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
    have : (4 : ℝ) / 2 ^ k < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact mul_pos Qv.hlen (by linarith)

/-- contact patches of the core: cubes of side `ξd` of the grid inside the core, with a face on `∂Q_c`. -/
def corePatch (k : ℕ) : Set (ℕ × ℕ × ℕ × Face) :=
  {q | (∀ i ∈ [q.1, q.2.1, q.2.2.1], 2 ≤ i ∧ i < 2 ^ k - 2) ∧
    (match q.2.2.2 with
      | .x1lo => q.1 = 2 | .x1hi => q.1 = 2 ^ k - 3 | .x2lo => q.2.1 = 2 | .x2hi => q.2.1 = 2 ^ k - 3
      | .tlo => q.2.2.1 = 2 | .thi => q.2.2.1 = 2 ^ k - 3)}

open Classical in
/-- all tiles of the virtual grid on `∂Q_c`, as pairs (cube of the grid, tile of that cube) -/
def coreTiles (P : Params) (Qv : Box) (k : ℕ) : Finset (Box × Tile) :=
  ((((Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k) ×ˢ Finset.range (2 ^ k) ×ˢ (Finset.univ : Finset Face)).filter
    (· ∈ corePatch k))).biUnion fun q =>
      ((allTiles P.B (subBox Qv k q.1 q.2.1 q.2.2.1)).filter (fun T => T.f = q.2.2.2)).image
        fun T => (subBox Qv k q.1 q.2.1 q.2.2.1, T))

/-- a discrete datum of a core record: end words, and for each crossing move its inner and outer half and face. -/
structure CoreDatum where
  wlo : Word
  whi : Word
  n : ℕ
  inn : Fin n → Unit1
  out : Fin n → Unit1
  f : Fin n → Face

def CoreDatum.rcd (d : CoreDatum) (ts : Fin d.n → ℝ) : Record :=
  ⟨d.wlo, d.whi, List.ofFn fun i => ⟨ts i, d.inn i, d.f i, faceFoot (d.f i) (d.inn i).x (ts i), .half⟩⟩

/-- the crossing moves are ordinary moves across the faces of `Q`; words are `e` off `Q` (so that distinct data
are distinct records). -/
def CoreDatum.Ok (Q : Box) (d : CoreDatum) : Prop :=
  (∀ x ∉ Q.sites, d.wlo x = .e ∧ d.whi x = .e) ∧ ∀ i, (d.f i).temporal = false ∧
    (d.inn i).x ∈ Q.sites ∧ (d.out i).x ∉ Q.sites ∧ adjacent (d.inn i).x (d.out i).x ∧
    faceDepth Q (d.f i) (d.inn i).x 0 = 0 ∧ faceDepth Q (d.f i) (d.out i).x 0 = -1 ∧
    ordMove (d.inn i).a (d.out i).a (d.inn i).a' (d.out i).a' = true

/-- items 1 and 2 of D.17′ for one record `r` of the core of `Qv` -/
structure GoodCore (P : Params) (a ω : ℝ) (v : V3_D) (Qv Qc : Box) (k : ℕ) (r : Record) : Prop where
  wf : WellFormed Qc r
  t2 : ((∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.j = lastLevel P.B p.1.s), KP p.1 r p.2 : ℕ) : ℝ)
    ≤ Qv.s ^ (2 + 3 * P.σ)
  t3 : r.clock.Nodup ∧ ∀ t ∈ r.clock, ∀ i ≤ 2 ^ lastLevel P.B Qv.s,
    qAp P Qv.s ≤ |t - tplane Qv (lastLevel P.B Qv.s) i|
  t4 : ((gaps r.clock).map fun g => logp (qAp P Qv.s / g)).sum ≤ Qv.s ^ P.σ * (a ^ 2 * Qv.s ^ 3) / Qv.s
  t6a : ∀ p ∈ coreTiles P Qv k, Bad P P.h₀ p.1 r p.2 → p.2.width p.1 < Qv.s ^ P.ζ
  t6b : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => Bad P P.h₀ p.1 r p.2), p.2.width p.1 ^ 3 ≤
    Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)
  t7 : open Classical in ∑ p ∈ (coreTiles P Qv k).filter (fun p => p.2.width p.1 ≤ 3 * Qv.s ^ P.ζ),
    p.2.width p.1 * max 0 (KP p.1 r p.2 - P.C₀ * Qv.s ^ (2 * P.σ) * p.2.width p.1 ^ 2) ≤
      Qv.s ^ (-10 * P.σ) * (a ^ 2 * Qv.s ^ 3)
  trace : ∑ p ∈ coreTiles P Qv k, p.2.width p.1 ^ 3 *
    hfun (flux P p.1 r p.2 / p.2.width p.1 ^ 2 - a * p.2.f.dot v) ≤ ω * (a ^ 2 * Qv.s ^ 3)

/-- **Lemma D.17′ (exposed core)**, line 3399. `ξ = 2^{-k}`, `k ≥ 5`. The measure `d𝔠` is a finite set `F` of
discrete data with a measurable set of increasing time vectors for each, counting measure times `(τ/2)^n dt`.
Deviations: (i) "period-compatible position": the spatial corner has a prescribed residue `o` mod `b₀`, the time
phase is `θ`. (ii) The constant `c₁` of the measure of `Θ` is chosen after `ξ, ω` and before `j` (the text gives no
order). (iii) `Z_core` in the open convention (the text names none). (iv) the virtual cell is a near-cube. -/
def D_17' : Prop := ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ z v, HasGrad q z v → ∀ (k : ℕ) (hk : 5 ≤ k), ∀ ω > 0, ∃ c₁ > 0, ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop,
  ∀ o : ℤ × ℤ, ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 1 ∧ ENNReal.ofReal c₁ ≤ volume Θ ∧
  ∀ θ ∈ Θ, ∃ Qv : Box, Near c Qv ∧ Qv.s = dj (R.D n) j ∧ (b₀ : ℤ) ∣ Qv.x1 - o.1 ∧ (b₀ : ℤ) ∣ Qv.x2 - o.2 ∧
    (∃ i : ℤ, Qv.t0 = θ + i) ∧
    ∃ (F : Finset ℕ) (d : ℕ → CoreDatum) (G : ∀ i, Set (Fin (d i).n → ℝ)),
      (∀ i ∈ F, ∀ i' ∈ F, d i = d i' → i = i') ∧
      (∀ i ∈ F, (d i).Ok (coreBox Qv k hk) ∧ MeasurableSet (G i) ∧ ∀ ts ∈ G i, StrictMono ts ∧
        GoodCore (R.S n).P (aR (R.S n).P (R.D n)) ω v Qv (coreBox Qv k hk) k ((d i).rcd ts)) ∧
      lower ((R.S n).P.p * (coreBox Qv k hk).vol -
          aR (R.S n).P (R.D n) ^ 2 * (coreBox Qv k hk).vol * (qstar q v + ω))
        (∑ i ∈ F, ∫⁻ ts in G i, ENNReal.ofReal (((R.S n).P.τ / 2) ^ (d i).n) *
          Zfree (R.S n) 0 .open_ (coreBox Qv k hk) ((d i).rcd ts))

/-- period-compatible position: both time faces have the same phase modulo 1 (the spatial faces are on
`o + b₀ℤ²` by `Near`). MODEL: the weakest reading; the text does not define the term. -/
def PerCompat (Q : Box) : Prop := ∃ i : ℤ, Q.len = i

/-- **Lemma D.17″ (exposed cell), (L4)**, line 3425. Order: `M_v, ε₁`, then `ε'` (before the sequence: "depending
only on M_v, ε₁ and fixed constants"), then the list `z_k`, then `j₁`, then `j`, then `R`. The near-cube has nominal
side EXACTLY `d_j` (`2^{-j}R` rounded down), as the text says. All conventions, all crossing times in the slots. -/
def D_17'' : Prop := ∀ Mv > 0, ∀ ε₁ > 0, ∃ ε' > 0, ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ),
  Density R qj q → ∀ (N : ℕ) (z v : Fin N → V3_D), (∀ k, HasGrad q (z k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ Mv) →
  ∃ j₁, ∀ j ≥ j₁, ∀ᶠ n in atTop, ∀ (k : Fin N) (Q : Box) (lam : Record) (u : Face → ℝ) (ext : Ext),
    Near c Q → Q.s = dj (R.D n) j → PerCompat Q → ext.fits Q lam → Regular Pal (R.S n).P Q lam u →
    (∀ f, |u f - aR (R.S n).P (R.D n) * f.dot (v k)| ≤ ε' * aR (R.S n).P (R.D n)) →
    lower ((R.S n).P.p * Q.vol - aR (R.S n).P (R.D n) ^ 2 * Q.vol * (qstar q (v k) + ε₁))
      (Zfree (R.S n) 0 ext Q lam)

/-- **Theorem D.17 (unpinned lower), (D14)**, line 3431. `liminf ≥ -min` is written: for every real `C` above the
minimum the bound with `C` holds eventually. `ClassA` = `𝒜(A₅)` (with (Q), the separation exponent `Csep`, inclusive
net count zero). The equality `min = 𝒞_∞(ℓ)` is E.15(5) and is stated as `E_15_5`. Deviations: zero field and all
conventions (the text names neither); added actions are read by `Φ` like ordinary actions (needed in D.18). -/
def D_17 : Prop := ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (A₅ Csep : ℝ) (l : FluxSys_D),
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsNearCube c.k₀ ∧ (ext n).fits (Q n) (lam n)) →
    (∀ n, ClassA (R.S n).P A₅ Csep (Q n) (lam n)) →
    FluxConv R (fun n => aR (R.S n).P (R.D n)) Q lam l → tot l = 0 →
    ∀ C : ℝ, Cmin q l < ENNReal.ofReal C → ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - C * TR (R.S n).P (R.D n)) (Zfree (R.S n) 0 (ext n) (Q n) (lam n))

/-- E.15(5), line 1650, for a flux system with (E14)-type limit: used only to rewrite the right side of (D14). -/
def E_15_5 (q : V3_D → ℝ) (l : FluxSys_D) : Prop := tot l = 0 → Cmin q l = Clam q l ⊤

/-- the record with prescribed pins added at times `t` -/
def addPins (lam : Record) {N : ℕ} (u : Fin N → Unit1) (f : Fin N → Face) (t : Fin N → ℝ) : Record :=
  { lam with acts := lam.acts ++ List.ofFn fun i => ⟨t i, u i, f i, faceFoot (f i) (u i).x (t i), .added⟩ }

/-- a list of `N` pins with slots `[s i, s i + ℓ']` as in D.18: sites within 4 of the faces, slots of length
`ℓ' = D^{-C}` at distance `D^{-C}` from each other, the clock list and the elementary planes, inside the box. -/
structure PinSlots (P : Params) (Csep : ℝ) (Q : Box) (lam : Record) {N : ℕ} (u : Fin N → Unit1)
    (f : Fin N → Face) (s : Fin N → ℝ) : Prop where
  pin : ∀ i, pinMove (u i).a (u i).a' = true
  site : ∀ i, (u i).x ∈ Q.sites
  inside : ∀ i, Q.t0 < s i ∧ s i + Q.s ^ (-Csep) < Q.t1
  near : ∀ i, ∀ t ∈ Set.Icc (s i) (s i + Q.s ^ (-Csep)), 0 ≤ faceDepth Q (f i) (u i).x t ∧ faceDepth Q (f i) (u i).x t ≤ 4
  self : ∀ i j, i ≠ j → 2 * Q.s ^ (-Csep) ≤ |s i - s j|
  clock : ∀ i, ∀ t ∈ Set.Icc (s i) (s i + Q.s ^ (-Csep)), ∀ r ∈ lam.clock, Q.s ^ (-Csep) ≤ |t - r|
  plane : ∀ i, ∀ t ∈ Set.Icc (s i) (s i + Q.s ^ (-Csep)), ∀ k ≤ 2 ^ lastLevel P.B Q.s,
    Q.s ^ (-Csep) ≤ |t - tplane Q (lastLevel P.B Q.s) k|

/-- slot times -/
def slotSet (Csep : ℝ) (Q : Box) {N : ℕ} (s : Fin N → ℝ) : Set (Fin N → ℝ) :=
  {t | ∀ i, t i ∈ Set.Icc (s i) (s i + Q.s ^ (-Csep))}

/-- **Lemma D.18 (pins as prescribed actions)**, line 3472. `inf_t` is written with an arbitrary lower bound `m`.
`g = e^{-H_act} > 0`. Zero field (the text shows none). `Z⁰` is unpinned with the full potential: added actions carry
`pin = false`, so no term is omitted. -/
def D_18 : Prop := ∃ C : ℝ, ∀ (S : State), StateOk P₀ c S → ∀ (Csep : ℝ) (Hact : ℝ≥0∞), Hact ≠ ⊤ →
  ∀ (Q : Box) (lam : Record) (ext : Ext) (N : ℕ) (u : Fin N → Unit1) (f : Fin N → Face) (s : Fin N → ℝ),
    1 ≤ Q.s → (∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1) → ext.fits Q lam →
    PinSlots S.P Csep Q lam u f s → ∀ m : ℝ,
    (∀ t ∈ slotSet Csep Q s, lower m (Zfree S 0 ext Q (addPins lam u f t))) →
    lower (N * Real.log (Real.sqrt 2 * gOf Hact * S.P.τ * Q.s ^ (-Csep)) - C * S.P.ε₀ * N + m)
      (Zcirc S.P (gOf Hact) 0 (PhiOn S.Φ Q ext) Q lam)

/-- `λ_D = H_act/(a_D(H) D)` -/
def lamD (P : Params) (H Hact : ℝ≥0∞) (D : ℝ) : ℝ≥0∞ := Hact / ENNReal.ofReal (amp P H D * D)

/-- **Theorem D.19 (pinned lower, λ>0), (D15)**, line 3481. Cube `Q_D`, `H < ∞`, (B9), `λ_D → λ ∈ (0,∞]`, `b = 0`,
walls regular and admitted at `(D,H)`, fluxes normalised by `a_D(H)D²` converge to `ℓ`, density along the run. -/
def D_19 : Prop := ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ (H Hact : ℕ → ℝ≥0∞) (lm : ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext) (l : FluxSys_D),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) → 0 < lm →
    Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 lm) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).fits (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Admitted (R.S n).P (H n) (Q n) (lam n)) →
    FluxConv R (fun n => amp (R.S n).P (H n) (R.D n)) Q lam l →
    (∀ᶠ n in atTop, amp (R.S n).P (H n) (R.D n) = R.D n ^ (-(R.S n).P.γ)) ∧
    ∀ C : ℝ, Clam q l lm < ENNReal.ofReal C → ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - C * TT (R.S n).P (H n) (R.D n) - (Hact n).toReal * mAbs (Q n) (lam n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))

/-- **Lemma D.20 (pinned lower, λ=0), (D16)**, line 3500. The text does not list S-prior(D), although the proof uses
(P5); it is built into `Run` here. `o(T)` is `≤ εT` eventually. -/
def D_20 : Prop := ∀ (R : Run A P₀ c) (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ ⊤ ∧ H n ≠ 0 ∧ RatesB9 (R.S n).P (H n) (Hact n) (R.D n)) →
    Tendsto (fun n => lamD (R.S n).P (H n) (Hact n) (R.D n)) atTop (𝓝 0) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).fits (Q n) (lam n)) →
    (∀ n, ¬ Screened (R.S n).P (H n) (R.D n) ∧ Admitted (R.S n).P (H n) (Q n) (lam n)) →
    ∀ ε > 0, ∀ᶠ n in atTop,
      lower ((R.S n).P.p * (Q n).vol - ε * TT (R.S n).P (H n) (R.D n) - (Hact n).toReal * mAbs (Q n) (lam n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))

/-- **Lemma D.21 (screened shell), (B12)**, line 3511. The text states neither S-prior(D) nor "for large D"; both are
used in the proof (Theorem D.17 at side `D - O(1)`). Tests 1–4 only. (D17) is part of `ExpOk`. -/
def D_21 : Prop := ∀ (R : Run A P₀ c) (H Hact : ℕ → ℝ≥0∞) (Q : ℕ → Box) (lam : ℕ → Record) (ext : ℕ → Ext),
    (∀ n, H n ≠ 0 ∧ H n ≤ ENNReal.ofReal (R.D n ^ (R.S n).P.ξ₁) ∧ Hact n ≤ H n) →
    (∀ n, (Q n).s = R.D n ∧ (Q n).IsCube ∧ (ext n).fits (Q n) (lam n) ∧ WellFormed (Q n) (lam n) ∧ (lam n).added = []) →
    (∀ n, test1 (H n) (Q n) (lam n) ∧ test2 (R.S n).P (tol₀ (R.S n).P) (Q n) (lam n) ∧
      test3 (R.S n).P (Q n) (lam n) ∧ test4 (R.S n).P (tol₀ (R.S n).P) (H n) (Q n) (lam n)) →
    ∀ ε > 0, ∀ᶠ n in atTop, lower ((R.S n).P.p * (Q n).vol - ε * TT (R.S n).P (H n) (R.D n))
        (Zcirc (R.S n).P (gOf (Hact n)) 0 (PhiOn (R.S n).Φ (Q n) (ext n)) (Q n) (lam n))

/-- **Lemma D.16(i)**, line 3379, with the improved constant `C_q` of line 3385 as the second bound. `c_per, C₃` are
fixed before the run. Locally uniform convergence is written on balls. -/
def D_16_i (cper C₃ Cq : ℝ) : Prop := ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∃ j₀, (∀ j ≥ j₀, (∀ z, cper * V3_D.sq z ≤ qj j z ∧ qj j z ≤ C₃ * V3_D.sq z ∧ qj j z ≤ Cq * V3_D.sq z ∧
      qj j z ≤ qj (j + 1) z) ∧ ConvexOn ℝ Set.univ (qj j)) ∧
    ConvexOn ℝ Set.univ q ∧ (∀ z, cper * V3_D.sq z ≤ q z ∧ q z ≤ C₃ * V3_D.sq z ∧ q z ≤ Cq * V3_D.sq z) ∧
    ∀ r > 0, ∀ ε > 0, ∃ j₁, ∀ j ≥ j₁, ∀ z, V3_D.sq z ≤ r → |qj j z - q z| ≤ ε

/-- **Lemma D.16(ii)**, first sentence: boxes with dimensions in `[κD, D/κ]`, uniform in the box. The second sentence
(fields constant on the pieces of a polyhedral partition) is NOT ENCODED: the current of a non-constant field is not
among the shared definitions. -/
def D_16_ii : Prop := ∀ (R : Run A P₀ c) (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ), Density R qj q →
  ∀ κ > 0, ∀ z : V3_D, ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q : Box,
    (∀ x ∈ [(Q.L1 : ℝ), (Q.L2 : ℝ), Q.len], κ * R.D n ≤ x ∧ x ≤ R.D n / κ) →
    openSup (R.S n) c.str Q (aR (R.S n).P (R.D n) • z) ≤
      (((R.S n).P.p * Q.vol + aR (R.S n).P (R.D n) ^ 2 * Q.vol * q z + ε * TR (R.S n).P (R.D n) : ℝ) : EReal)

/-- **Theorem D.4 (terminal lower), (D6)**, line 3134: `C', s₀` before `H`, the record, the exterior, rates, fields.
At `g = 0` test 1 gives `m_Q = 0`, and `(H_act).toReal = 0` at `⊤`, so the left side is `Z_∘`. -/
def D_4 : Prop := ∃ C' s₀ : ℝ, ∀ (S : State), StateOk P₀ c S → ∀ (H Hact : ℝ≥0∞) (Q : Box) (lam : Record)
  (ext : Ext) (b : V3_D), s₀ ≤ Q.s → H ≠ 0 → Q.IsCube → Admitted S.P H Q lam → ext.fits Q lam →
  RatesB9 S.P H Hact Q.s → FieldB10 S.P H Q.s b →
  lower (-C' * Q.s ^ (3 + 7 * S.P.σ) - (Hact.toReal) * mAbs Q lam)
    (Zcirc S.P (gOf Hact) b (PhiOn S.Φ Q ext) Q lam)

/-- rectangle of 8×8 squares, sides in `[r,4r]`, `r ≥ 16` -/
def Rect8 (r : ℝ) (Q : Box) : Prop :=
  16 ≤ r ∧ 8 ∣ Q.L1 ∧ 8 ∣ Q.L2 ∧ r ≤ Q.L1 ∧ (Q.L1 : ℝ) ≤ 4 * r ∧ r ≤ Q.L2 ∧ (Q.L2 : ℝ) ≤ 4 * r

/-- reserved positions `(3,3)`, `(5,5)` of every 8×8 square -/
def Reserved (Q : Box) (x : Site) : Prop :=
  ((x.1 - Q.x1) % 8 = 3 ∧ (x.2 - Q.x2) % 8 = 3) ∨ ((x.1 - Q.x1) % 8 = 5 ∧ (x.2 - Q.x2) % 8 = 5)

/-- **Lemma D.2 (standardisation)**, line 3109. `W N π` is the canonical word, `e` at the reserved positions.
Deviation: only its property used later is recorded (count `N`, parity `π`, reserved sites blank `e`); the exact
stocks (D3) are a consequence of the definition in the text and are not repeated. -/
def D_2 : Prop := ∃ C : ℝ, ∀ (Q : Box) (r : ℝ), Rect8 r Q → ∃ W : ℤ → ZMod 2 → Word,
  (∀ (N : ℤ) (π : ZMod 2), |(N : ℝ) - Q.sites.card| ≤ 0.15 * Q.sites.card → count Q.sites (W N π) = N ∧
    parity Q.sites (W N π) = π ∧ ∀ x ∈ Q.sites, Reserved Q x → W N π x = .e) ∧
  ∀ w, Mobile Q.sites w →
    (|(count Q.sites w : ℝ) - Q.sites.card| ≤ 0.15 * Q.sites.card →
      Joined Q.sites (C * r ^ 3) w (W (count Q.sites w) (parity Q.sites w))) ∧
    (|(count Q.sites w : ℝ) - Q.sites.card| ≤ 0.2 * Q.sites.card → ∃ w', Joined Q.sites (C * r ^ 3) w w' ∧
      (∀ x ∈ Q.sites, Reserved Q x → w' x = .e) ∧
      (Q.sites.filter fun x => w' x = .c).card ≤ 1 ∧ (Q.sites.filter fun x => w' x = .s).card ≤ 1)

/-- consecutive gaps `g₀,…,g_n` of the times with both ends of the box -/
def allGaps (Q : Box) (ts : List ℝ) : List ℝ := List.zipWith (fun a b => b - a) (Q.t0 :: ts) (ts ++ [Q.t1])

/-- **Lemma D.3 (terminal cell), (D5)**, line 3120. Times strictly increasing (the text: distinct). (D4) for the
count after every prefix. Deviation: for an empty list of actions the text's `g₀ = t₁ - t₋` is undefined; here the
only gap is `t₊ - t₋` and it is both first and last. `C` depends on the fixed data only. -/
def D_3 : Prop := ∃ C : ℝ, ∀ (S : State), StateOk P₀ c S → ∀ (Q : Box) (r : ℝ) (lam : Record) (ext : Ext) (b : V3_D),
  Rect8 r Q → 1 ≤ Q.len → ext.fits Q lam → Mobile Q.sites lam.wlo → Mobile Q.sites lam.whi →
  (∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1) → (lam.acts.map (·.t)).Pairwise (· < ·) →
  netCount Q lam = 0 → netParity Q lam = 0 →
  (∀ i ≤ lam.acts.length, |((count Q.sites lam.wlo + sumDn (lam.acts.take i) : ℤ) : ℝ) - Q.sites.card|
      ≤ 0.15 * Q.sites.card) →
  Real.sqrt (V3_D.sq b) ≤ 1 →
  let g := allGaps Q (lam.acts.map (·.t))
  lower (-C * (r ^ 3 * (Real.log r + logp (1 / g.headD 1) + logp (1 / g.getLastD 1)) +
        ((g.tail.dropLast.map fun x => r * (Real.log r + logp (1 / x))).sum)) -
      C * (S.P.ε₀ + Real.sqrt (V3_D.sq b)) * Q.vol - C * Real.sqrt (V3_D.sq b) * lam.acts.length * r)
    (Zfree S b ext Q lam)

/-- **Lemma D.1**, line 3095: the ordered integral of `j` moves of amplitude `τ/2` in a gap of length `ℓ`. -/
def D_1 : Prop := ∀ τ > 0, (∀ ℓ > 0, ∀ j : ℕ, ∫⁻ _ in {ts : Fin j → ℝ | StrictMono ts ∧ ∀ i, 0 < ts i ∧ ts i < ℓ},
    ENNReal.ofReal ((τ / 2) ^ j) = ENNReal.ofReal ((τ * ℓ / 2) ^ j / j.factorial)) ∧
  ∃ C : ℝ, ∀ ℓ > 0, ∀ j : ℕ, -(j : ℝ) * (C + Real.log (1 + j) + logp (1 / ℓ)) ≤
    Real.log ((τ * ℓ / 2) ^ j / j.factorial)

/-- **Lemma D.6(1)** integer flows, line 3169. Finite multigraph with edge map `(src, tgt)`. -/
def D_6_1 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (f : E → ℝ),
  (∀ v, ∃ k : ℤ, ∑ e, ((if src e = v then f e else 0) - if tgt e = v then f e else 0) = k) →
  ∃ g : E → ℤ, (∀ e, g e = ⌊f e⌋ ∨ g e = ⌈f e⌉) ∧
    ∀ v, ∑ e, ((if src e = v then (g e : ℝ) else 0) - if tgt e = v then (g e : ℝ) else 0) =
      ∑ e, ((if src e = v then f e else 0) - if tgt e = v then f e else 0)

/-- **Lemma D.6(2)** parity demands: bits supported on any edge set `T` that connects all vertices (in particular
the edges of a spanning tree). -/
def D_6_2 : Prop := ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V) (T : Set E),
  (∀ v w, Relation.ReflTransGen (fun x y => ∃ e ∈ T, (src e = x ∧ tgt e = y) ∨ (src e = y ∧ tgt e = x)) v w) →
  ∀ d : V → ZMod 2, ∑ v, d v = 0 →
  ∃ b : E → ZMod 2, (∀ e ∉ T, b e = 0) ∧
    ∀ v, ∑ e, ((if src e = v then b e else 0) + if tgt e = v then b e else 0) = d v

/-- **Lemma D.6(3)** splitting: areas additive, integer total `N = νA + vR + E`; integer child totals with the same
sum and `|E_c| ≤ 1 + |E|/4`; in particular `≤ 2` if `|E| ≤ 4`. -/
def D_6_3 : Prop := ∀ (ν v E R : ℝ) (N : ℤ) (A : Fin 4 → ℝ), (N : ℝ) = ν * ∑ i, A i + v * R + E →
  ∃ M : Fin 4 → ℤ, ∑ i, M i = N ∧ ∀ i, |(M i : ℝ) - (ν * A i + v * (R / 4))| ≤ 1 + |E| / 4

#print axioms D_17
end FH
