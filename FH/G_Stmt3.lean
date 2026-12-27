/-
FH.G_Stmt3: Lemma G.12 to Theorem G.20 of the working text.md, (GP), S-prior for all slopes of the window, and the density `q` of (G36),
as propositions. A `def … : Prop` is a statement, not a theorem.
-/
import FH.G_Stmt2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHG
open FH
variable (rk : RankRule) (M : Model) (F : Fix3) (q : Par)

/-! ## G.7 -/

/-- (C23) for `n = 2` as Part G uses it, constant `e2 = ε₂(R₀)`: second differences in the real field of the potential on the torus, for
fields up to `(log(2+d))^{-11M}`, which is below `δ_{J-1}/2` for large `d` by `R_{J-1} ≤ (log(2+d))^M`. -/
def Eps2 (μ : ℝ) (d J : ℕ) (e2 : ℝ) : Prop := ∀ (g : ℝ) (y h : Fld), G11 F d g → y.hor = h.hor →
  y.nm ≤ Real.log (2 + d) ^ (-11 * F.M) → h.nm ≤ Real.log (2 + d) ^ (-11 * F.M) → ∀ w base mk,
  |PhiT (M.pref F q μ (Jd F q d) (y.add h 1) g) d J w base mk + PhiT (M.pref F q μ (Jd F q d) (y.add h (-1)) g) d J w base mk -
    2 * PhiT (M.pref F q μ (Jd F q d) y g) d J w base mk| ≤ e2 * h.nm ^ 2 * tvol d J

/-- the standing data of G.12–G.14 for one torus -/
def Set14 (h : HC) (s₀ CK L₁ μ m : ℝ) (d J R : ℕ) : Prop :=
  4 ≤ d ∧ G7 F q L₁ ∧ Hyp9 rk M F q s₀ CK μ m d J ∧ AnchorHyp M F q h L₁ d R

/-- Lemma G.12 (l. 2899), (G25). The text states no hypothesis on the anchor and the slope; the proof uses (G9), so the setting of G.5 is
added here (see report). `Real.log` is the logarithm of the absolute value. -/
def G_12 : Prop := ∀ h : HC, ∃ c1 > 0, ∃ C > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0,
  ∀ F : Fix3, F.Ok → F.θ = θ → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁, G7 F q L₁ →
  ∀ μ m (d J R : ℕ), d0 ≤ d → TorOk F d J → InI M F q d μ → Sub M q.ε μ m → AnchorHyp M F q h L₁ d R →
  ∀ (y : Fld) (g : ℝ), wd F d ≤ g → g ≤ 1 → Real.sqrt (y.b1 ^ 2 + y.b2 ^ 2) ≤ c1 → |y.s| ≤ c1 → |y.v| ≤ Cy * (d : ℝ) ^ (-F.γ) →
    Pd M q μ m d J y g ≤ (prm M F q μ m).p + C * (y.b1 ^ 2 + y.b2 ^ 2 + y.v ^ 2 + y.s ^ 2 + g) + Cθ / d + C * brk F q L₁ d

/-- the field `𝖻 e` with skew field `s` on axis `hor` -/
def fe (e : ℝ × ℝ) (hor : Bool) (b s : ℝ) : Fld := ⟨b * e.1, b * e.2, 0, s, hor⟩
/-- unit vector with `e_j ≥ 1/√2` on the axis of the skew field -/
def UE (e : ℝ × ℝ) (hor : Bool) : Prop := e.1 ^ 2 + e.2 ^ 2 = 1 ∧ (Real.sqrt 2)⁻¹ ≤ (if hor then e.1 else e.2)

/-- Lemma G.13 (l. 2904), (G26), (G27). Hypotheses of Theorem G.9 at `d` added (the proof uses G.9(b); the text does not say so). -/
def G_13 : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∀ Cy > 0, ∀ n : ℕ, ∃ d0,
  ∀ q : Par, q.Ok F t → ∀ μ m (d J : ℕ), d0 ≤ d → Hyp9 rk M F q s₀ CK μ m d J → ∀ e2, Eps2 M F q μ d J e2 →
  ∀ e hor b g s, UE e hor → Real.sqrt (b ^ 2 + s ^ 2) ≤ Cy * (d : ℝ) ^ (-F.γ) → G11 F d g →
    let P := fun b s => Pd M q μ m d J (fe e hor b s) g
    P 0 0 - C * e2 * b ^ 2 - (d : ℝ) ^ (-(n : ℝ)) ≤ P b 0 ∧
    P b 0 + s * deriv (P b) 0 ≤ (P (2 * b) 0 + P 0 (2 * s)) / 2 + C * s ^ 2 + C * e2 * (b ^ 2 + s ^ 2) + (d : ℝ) ^ (-(n : ℝ))

/-- Theorem G.14 (l. 2910). `c_per, C_per, ε₂^*` microscopic, before `θ`, the exponents and `a₀`. The threshold `d₀` for error `η` is chosen
after items 1–3 (`F`), `a₀`, `z = (z,ζ)`, before `D_f, Λ, r₀, ε₀, R₀, ε, L₁` and the slope. In (G29) the threshold depends on `C_y`. -/
def G_14 : Prop := ∀ h : HC, ∃ cper > 0, ∃ Cper > 0, ∃ e2s > 0, ∀ θ, 0 < θ → θ ≤ 1 / 8 → ∃ Cθ > 0, ∀ F : Fix3, F.Ok → F.θ = θ →
  F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
  (∀ a0 > 0, ∀ z : Fin 3 → ℝ, ∀ et > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ a, (a = a0 * (d : ℝ) ^ (-F.γ) ∨ a = a0 * (d : ℝ) ^ (-F.γ')) →
      cper * sq3 z - et ≤ (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ∧
      (a ^ 2)⁻¹ * (Pp M F q μ m d J (fun i => a * z i) - (prm M F q μ m).p) ≤ Cper * sq3 z + et) ∧
  ∀ Cy > 0, ∃ d0, ∀ q : Par, q.Ok F t → ∀ L₁ μ m (d J R : ℕ), d0 ≤ d → Set14 rk M F q h s₀ CK L₁ μ m d J R →
    (∃ e2 ≤ e2s, Eps2 M F q μ d J e2) → ∀ z, n3 z ≤ Cy * (d : ℝ) ^ (-F.γ) →
      Pp M F q μ m d J z ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d ∧
      Pd M q μ m d J (Fld.of z) (wd F d) ≤ (prm M F q μ m).p + Cper * sq3 z + Cθ / d + Cper * brk F q L₁ d

/-! ## G.8 -/

/-- the wall of G.8: prescribed words, prescribed half-actions (records without caps), open or conditional exterior -/
def WallOk (Q : Box) (lam : Record) (ext : ExtM) : Prop := Unrestr Q lam ∧ ext.fits Q lam
/-- open unmarked kernel of `Q` with free pins at rate `z₀`, field `b`, reference potential at side `D` -/
def Zu (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (ext : ExtM) (Q : Box) (lam : Record) (f : FreeList → ℝ≥0∞) : ℝ≥0∞ :=
  ZoF (prm M F q μ m) z0 b (Pref M F q μ D) ext Q lam f
/-- (G30) -/
def G30 (D κ' z0 : ℝ) : Prop := z0 = 0 ∨ (0 < z0 ∧ z0 ≤ Real.exp (-(D ^ κ')))

/-- inner cube of Lemma G.15: side `l`, time faces at half-integers, spatial faces on the grid, distance at least `eD/2` from the faces -/
def InnerOk (Q Q' : Box) (e : ℝ) : Prop := Q'.IsCube ∧ (Q'.L1 : ℝ) = Q'.s ∧ (1 - 3 * e) * Q.s ≤ Q'.s ∧ Q'.s ≤ (1 - 2 * e) * Q.s ∧
  (∃ k : ℤ, Q'.t0 = k + 1 / 2) ∧ (∃ k : ℤ, Q'.t1 = k + 1 / 2) ∧
  (∀ x ∈ Q'.sites, ∀ f, e * Q.s / 2 ≤ faceDepth Q f x Q'.t0 ∧ e * Q.s / 2 ≤ faceDepth Q f x Q'.t1) ∧ Q'.sites ⊆ Q.sites
/-- distance to `½ℤ` -/
def dh (v : ℝ) : ℝ := |v - round (2 * v) / 2|
open Classical in
/-- the event `𝓔` of Lemma G.15 in terms of the times of the lateral crossing moves; `q' = D^{-2}/C` -/
def EvE (Q' : Box) (D Cq Ce : ℝ) (fl : FreeList) : Prop :=
  let v := (halves Q' fl).map (·.t)
  (v.length : ℝ) ≤ Ce * D ^ 2 ∧
    ((gaps v).map fun g => logp (D ^ (-2 : ℝ) / Cq / g)).sum + (v.map fun x => logp (D ^ (-2 : ℝ) / Cq / dh x)).sum ≤ Ce * D ^ 2

open Classical in
/-- Lemma G.15 (l. 2948). `C` of `q'` microscopic; `C_e` on `e, C_a`. No threshold for `D` is stated in the text; here `D ≥ D₀(e,C_a)` (a side
in `[(1-3e)D,(1-2e)D]` on the grid needs it). -/
def G_15 : Prop := ∃ Cq > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ e, 0 < e → e ≤ 1 / 20 → ∀ Ca, ∃ Ce > 0, ∃ D0, ∀ q : Par, q.Ok F t →
  ∀ μ m (Q : Box) (lam : Record) (ext : ExtM) (b : Fin 3 → ℝ) (z0 : ℝ), D0 ≤ Q.s → Q.IsCube → WallOk Q lam ext → n3 b ≤ 1 → 0 ≤ z0 → z0 ≤ 1 →
  InI M F q Q.s μ → PotOkM q.ε₀ (Pref M F q μ Q.s) → er (Real.exp (-(Ca * Q.s ^ 3))) ≤ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) →
  ∃ Q', InnerOk Q Q' e ∧ Zu M F q μ m Q.s z0 b ext Q lam (fun _ => 1) ≤
    2 * Zu M F q μ m Q.s z0 b ext Q lam (fun fl => if EvE Q' Q.s Cq Ce fl then 1 else 0)

/-- the crossing moves of `Q'`: exactly one end in `Q'` -/
def CrossEv (Q' : Box) : FreeEvent → Prop
  | .move x h a b a' b' => ordMove a b a' b' = true ∧ ¬ (x ∈ Q'.sites ↔ nbr x h ∈ Q'.sites)
  | .pin .. => False
open Classical in
/-- `∫_𝓔 dΠ(ξ) Z_{Q'}(ξ)` of (G32): sum over words at the two time faces, crossing moves with their rates and tilts (`Π`), times the open
core kernel with these data at rate `z₀` -/
def coreInt (μ m D z0 : ℝ) (b : Fin 3 → ℝ) (Q' : Box) (E : FreeList → Prop) : ℝ≥0∞ := let P := prm M F q μ m
  ∑' ww : {w : Word × Word // ∀ x, x ∉ Q'.sites → w.1 x = .e ∧ w.2 x = .e}, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent,
    ∫⁻ ts in simplex Q' n, if (∀ i, CrossEv Q' (ev i)) ∧ E ⟨n, ts, ev⟩ then
      er ((∏ i, amplitude P 0 (ev i)) * Real.exp (b 0 * current P Q' ev 0 0 + b 1 * current P Q' ev 0 1)) *
        Zu M F q μ m D z0 b .open_ Q' ⟨ww.1.1, ww.1.2, halves Q' ⟨n, ts, ev⟩⟩ (fun _ => 1) else 0

/-- Theorem G.16 (l. 2957), (G32). `d = l + 2k₀b₀` even, torus of side and period `d`, hypotheses of Theorem G.9 at `d`. -/
def G_16 : Prop := ∀ Cq > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr, ∃ k0 : ℕ, ∀ κ', F.κs < κ' → ∀ Cy > 0, ∀ e, 0 < e → e ≤ 1 / 20 →
  ∀ Ce > 0, ∃ Ce' > 0, ∃ D0, ∀ q : Par, q.Ok F t → ∀ μ m (Q' : Box) (D z0 : ℝ) (b : Fin 3 → ℝ) (d : ℕ), D0 ≤ D →
  Q'.IsCube → (Q'.L1 : ℝ) = Q'.s → (1 - 3 * e) * D ≤ Q'.s → Q'.s ≤ (1 - 2 * e) * D → (∃ k : ℤ, Q'.t0 = k + 1 / 2) → d = Q'.L1 + 2 * k0 * b₀ →
  n3 b ≤ Cy * D ^ (-F.γ) → G30 D κ' z0 → Hyp9 rk M F q s₀ CK μ m d d →
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce))
    (tvol d d * Pd M q μ m d d (Fld.of b) (wd F d) + Ce' * D ^ (2 + F.κs) * Real.log (2 * D)) ∧
  upper (coreInt M F q μ m D z0 b Q' (EvE Q' D Cq Ce)) (tvol d d * Pp M F q μ m d d b + Ce' * D ^ (2 + F.κs) * Real.log (2 * D) + 1)

/-- S-prior(`D`) for every slope of the window (J1) **of each side** (F.0, ) -/
def SPrAll (t : Thr) (s₀ D : ℝ) : Prop := q.Ok F t ∧ (∀ s μ m, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D → InI M F q s μ → Sub M q.ε μ m →
  LocAt M F q rk μ m s) ∧ ∀ s μ m, 0 < s → InI M F q s μ → Sub M q.ε μ m → D4 F q (M := M) s₀ μ m
/-- hypotheses of Theorem G.14 on a torus of side `d` that are not part of S-prior: (G7), an anchor with Part H, `ε₂(R₀) ≤ ε₂^*` -/
def Hyp14 (h : HC) (e2s L₁ μ : ℝ) (d J : ℕ) : Prop := G7 F q L₁ ∧ (∃ R, AnchorHyp M F q h L₁ d R) ∧ ∃ e2 ≤ e2s, Eps2 M F q μ d J e2

/-- Theorem G.17 (l. 2974), (G34), (G35). `C_per` is the constant of G.14; `C_σ` depends on `σ` and the grading, `C` is microscopic. -/
def G_17 (h : HC) (Cper e2s : ℝ) : Prop := ∃ C > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ Cs > 0,
  (∀ e, 0 < e → e ≤ 1 / 20 → (C * e) ^ F.ξ ≤ 1 / 2 → ∃ Ce > 0, ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + (Cper + C * e * F.X.C₁) * sq3 b * Q.vol +
      Cs * (1 + F.X.C₂) * e ^ F.σ * Q.s ^ (2 + F.σ) + Ce * Q.s ^ (2 + F.κs) * Real.log (2 * Q.s))) ∧
  (8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m (Q : Box) (lam : Record) (ext : ExtM) (H Hact : ℝ≥0∞)
    (b : Fin 3 → ℝ), D0 ≤ Q.s → SPrAll rk M F q t s₀ Q.s → InI M F q Q.s μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * Q.s ≤ d → (d : ℝ) ≤ (1 - e) * Q.s → Hyp14 M F q h e2s L₁ μ d d) →
    Q.IsCube → WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + F.X.C₁ / 4 * sq3 b * Q.vol +
      F.X.C₂ / 4 * Q.s ^ (2 + F.σ)))

/-! ## G.9: the density `q` -/

/-- one member of a sequence `R → ∞`: side, items 4–5, `L₁`, slope, subgradient -/
structure Mem where
  R : ℝ
  q : Par
  L₁ : ℝ
  μ : ℝ
  m : ℝ
def Mem.a (c : Mem) (F : Fix3) : ℝ := c.R ^ (-F.γ)
def Mem.P (c : Mem) (F : Fix3) (M : Model) : Params := prm M F c.q c.μ c.m
/-- sequences of G.9: S-prior(`R`), the slope in the window of `R`, and the hypotheses of Theorem G.14 at fixed fractions of `R` -/
structure SeqG (t : Thr) (h : HC) (e2s s₀ : ℝ) (c : ℕ → Mem) : Prop where
  top : Tendsto (fun n => (c n).R) atTop atTop
  pri : ∀ n, SPrAll rk M F (c n).q t s₀ (c n).R
  slope : ∀ n, InI M F (c n).q (c n).R (c n).μ ∧ Sub M (c n).q.ε (c n).μ (c n).m
  h14 : ∀ f, 0 < f → f < 1 → ∀ᶠ n in atTop, ∀ d J : ℕ, TorOk F d J → f * (c n).R ≤ d → (d : ℝ) ≤ (1 - F.X.cgap) * (c n).R →
    Hyp14 M F (c n).q h e2s (c n).L₁ (c n).μ d J

/-- `2^{-j}R` rounded down to the grid -/
def Dj (j : ℕ) (R : ℝ) : ℝ := b₀ * ⌊R / 2 ^ j / b₀⌋₊
/-- `sup_walls log Z_∅(·; b)|_{g=0} - p|Q|` over cubes of side `s`, open unmarked unpinned kernel, unrestricted walls -/
def supL (μ m R s : ℝ) (b : Fin 3 → ℝ) : EReal := ⨆ (Q : Box) (lam : Record) (_ : Q.IsCube ∧ Q.s = s ∧ (Q.L1 : ℝ) = s ∧ Unrestr Q lam),
  logZ (Zu M F q μ m R 0 b .open_ Q lam fun _ => 1) - ((prm M F q μ m).p * Q.vol : ℝ)
/-- the quotient in (G36) -/
def rat (c : Mem) (j : ℕ) (z : Fin 3 → ℝ) : EReal :=
  supL M F c.q c.μ c.m c.R (Dj j c.R) (fun i => c.a F * z i) / ((c.a F ^ 2 * Dj j c.R ^ 3 : ℝ) : EReal)
/-- (G36) along a sequence on which all limits exist: `q_j` for `j ≥ 1`, `q = lim q_j` -/
def QLim (c : ℕ → Mem) (qj : ℕ → (Fin 3 → ℝ) → ℝ) (qq : (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ j ≥ 1, ∀ z, Tendsto (fun n => rat M F (c n) j z) atTop (𝓝 ((qj j z : ℝ) : EReal))) ∧ ∀ z, Tendsto (fun j => qj j z) atTop (𝓝 (qq z))

def Cvx (f : (Fin 3 → ℝ) → ℝ) : Prop := ConvexOn ℝ Set.univ f

/-- Lemma G.18 (l. 2993). `C₃` depends on `F` (it is the constant of (F7)). -/
def G_18 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ C3 > 0, ∀ c, SeqG rk M F t h e2s s₀ c →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ qj qq, QLim M F (c ∘ φ) qj qq ∧ (∀ j ≥ 1, ∀ z, 0 ≤ qj j z ∧ qj j z ≤ C3 * sq3 z ∧ qj j z ≤ qj (j + 1) z) ∧
    (∀ j ≥ 1, Cvx (qj j)) ∧ Cvx qq ∧ ∀ z, qq z ≤ C3 * sq3 z

/-- Lemma G.19 (l. 2999): tori of side and period `d_n`, `d_n/R_n → κ ∈ (0,1)` -/
def G_19 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ (d : ℕ → ℕ) κ, 0 < κ → κ < 1 → (∀ n, Even (d n)) → Tendsto (fun n => (d n : ℝ) / (c n).R) atTop (𝓝 κ) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop,
    Pp M F (c n).q (c n).μ (c n).m (d n) (d n) (fun i => (c n).a F * z i) ≤ ((c n).P F M).p + (c n).a F ^ 2 * (qq z + et)

/-- Theorem G.20 (l. 3003), (G37). Boxes with sides `ρ_i R` up to `O(b₀)`, `ρ_i ∈ (0,1]` fixed; walls of G.8, uniform. -/
def G_20 (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, F.Ok → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ c, SeqG rk M F t h e2s s₀ c → ∀ qj qq, QLim M F c qj qq →
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).R| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).R| ≤ b₀ → |S.len - ρ 2 * (c n).R| ≤ b₀ → S.len ≤ (c n).R →
    (S.L1 : ℝ) ≤ (c n).R → (S.L2 : ℝ) ≤ (c n).R → WallOk S lam ext → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) →
      upper (Zu M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) ext S lam fun _ => 1)
        (((c n).P F M).p * S.vol + (c n).a F ^ 2 * S.vol * (qq z + et))

end FHG
