/-
FH.I_Stmt: statements I.1-I.16 of Part I of the working text.md (lines 1808-2139) on the concrete matrices of FH.I_Model.
Constants are arguments or are quantified in the order of I.0: they do not see `L`, `ε`, the slope or the vector;
`Λ` may depend on `ε`.  liminf ≥ a is written "for every a' < a, eventually a' ≤ value".
-/
import FH.H_Stmt

open Matrix
open scoped ComplexConjugate Kronecker

noncomputable section
namespace FH.HI

/-! ## I.0 -/
/-- `ρ̃ = U ρ_L U†` characterised as in I.0: normalised projection onto `𝒢` -/
def IsRhoT (D : Local) (L : ℕ) [NeZero L] (ε μ : ℝ) (ρ : FOp L) : Prop := IsNormProj ρ (GG D L ε μ)
/-- "(from H.T1)" at one slope and one allowed `β` -/
def HT1at (D : Local) (CT c Cβ ε μ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∃ β, Allowed D.τ L β ∧ BHigh c Cβ L β ∧ ∀ j, H1at D CT ε μ β (hN L) L j
/-- the two inputs from Part H at `(ε, L)`, with one slope `μ_L` for both -/
def InputAt (D : Local) (CT Ctr c Cβ ε μ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  |μ| ≤ 1 ∧ HT1at D CT c Cβ ε μ L ∧ TrialAt D Ctr ε μ L

/-- mean of `b_p†b_p` over momenta in a set -/
def massD {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (ρ : Matrix C C ℂ)
    (S : Site L → Prop) [DecidablePred S] : ℝ := ∑ p : Site L, if S p then (ex ρ ((bp b p)ᴴ * bp b p)).re else 0
instance (L : ℕ) (u : ℝ) : DecidablePred fun p : Site L => 0 < pinf p ∧ pinf p ≤ u := fun _ => Classical.dec _
instance (L : ℕ) (u : ℝ) : DecidablePred fun p : Site L => pinf p ≤ u := fun _ => Classical.dec _
/-- mass of the punctured disk `0 < |p|_∞ ≤ u` -/
def mPunct {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (ρ : Matrix C C ℂ) (u : ℝ) : ℝ :=
  massD b ρ fun p => 0 < pinf p ∧ pinf p ≤ u
/-- mass of the disk `|p|_∞ ≤ u` -/
def mDisk {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (ρ : Matrix C C ℂ) (u : ℝ) : ℝ :=
  massD b ρ fun p => pinf p ≤ u
/-- zero-mode mass -/
def mZero {L : ℕ} [NeZero L] {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (ρ : Matrix C C ℂ) : ℝ :=
  (ex ρ ((bp b 0)ᴴ * bp b 0)).re

/-! ## I.1 -/
/-- Lemma I.1 (line 1847).  `L ≥ 4` from Part A. -/
def I_1 (D : Local) (C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ : ℝ,
    ∃ (cL : ℝ) (a : Site L → FOp L) (nD nV : ℕ) (X : Fin nD → Finset (Site L)) (DX : Fin nD → FOp L)
      (X' : Fin nV → Finset (Site L)) (VX : Fin nV → FOp L),
      Hmu D L ε μ = (cL:ℂ) • 1 + ∑ x, a x + Exch D.bF - (μ:ℂ) • Qop L + ∑ i, DX i + ∑ i, VX i ∧
      (∀ x, EvenOn {x} (a x) ∧ a x * Qop L = Qop L * a x ∧ a x = D.qF x * a x * D.qF x ∧
        ∀ v, D.g / ε^2 * (ev v (D.qF x)).re ≤ (ev v (a x)).re) ∧
      (∀ i, EvenOn (X i) (DX i) ∧ DX i * Qop L = Qop L * DX i ∧ DX i = D.QX (X i) * DX i * D.QX (X i)) ∧
      (∀ i, EvenOn (X' i) (VX i) ∧ VX i * Qop L = Qop L * VX i) ∧
      (∀ x, ∑ i, (if x ∈ X i then ((X i).card:ℝ)^2 * opN (DX i) else 0) ≤ C / ε) ∧
      ∀ x, ∑ i, (if x ∈ X' i then ((X' i).card:ℝ)^2 * opN (VX i) else 0) ≤ C * ε

/-! ## I.2 -/
/-- transport of a spin density matrix by a map of the sites: `(gρ)(∏ O_x) = ρ(∏ O_{gx})` -/
def permS {L : ℕ} [NeZero L] (g : Site L → Site L) (ρ : SOp L) : SOp L := fun s s' => ρ (fun x => s (g x)) (fun x => s' (g x))
def TransInv {L : ℕ} [NeZero L] (ρ : SOp L) : Prop := ∀ a, permS (fun x => x + a) ρ = ρ
/-- translation invariance on the electron space -/
def TransInvF {L : ℕ} [NeZero L] (ρ : FOp L) : Prop := ∀ a U, Implements L (fun x => x + a) U → U * ρ * Uᴴ = ρ
/-- Lemma I.2 (line 1857) -/
def I_2 (D : Local) : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ ω : FOp L, IsState ω →
  IsState (fill D ω) ∧ (TransInvF ω → TransInv (fill D ω)) ∧
  (∀ x y, ex (fill D ω) ((bS L x)ᴴ * bS L y) = ex ω ((D.bF x)ᴴ * D.bF y)) ∧
  ex (fill D ω) (HX L) = ex ω (Exch D.bF) ∧
  (∀ p, ex (fill D ω) ((bp (bS L) p)ᴴ * bp (bS L) p) = ex ω ((bp D.bF p)ᴴ * bp D.bF p)) ∧
  ‖ex (fill D ω) (nS L) - ex ω (Qop L)‖ ≤ 3 * ∑ x, (ex ω (D.qF x)).re

/-! ## I.3 -/
/-- the two kinds of state in Lemma I.3 -/
def Canon (D : Local) (L : ℕ) [NeZero L] (ε μ : ℝ) (ω : FOp L) : Prop :=
  (∃ χ ∈ GG D L ε μ, IsMom L χ ∧ ω = vst χ) ∨ IsRhoT D L ε μ ω
/-- Lemma I.3 (line 1868); uses only the trial input of Part H -/
def I_3 (D : Local) (Ctr C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, |μ| ≤ 1 → TrialAt D Ctr ε μ L →
    ∀ ω, Canon D L ε μ ω → (∀ x, (ex ω (D.qF x)).re ≤ C * ε^2 * ε) ∧
      (ex (fill D ω) (HX L)).re ≤ EX L + C * ε * Nn L

/-! ## I.4, I.5 -/
/-- (I5) as a form inequality, `Y = K_1 + K_2` -/
def I5at (D : Local) (C ε μ : ℝ) (L : ℕ) [NeZero L] : Prop :=
  ∀ j, ∀ v : Vec (Fock L × Fock L), -(C * Nn L * (hN L)^2) * ‖v‖^2 ≤
    (ev v (two (Hmu D L ε μ - (gs (Hmu D L ε μ) : ℂ) • 1) - (hN L : ℂ) • Jj D.bF j)).re
/-- Lemma I.4 (line 1879) -/
def I_4 (D : Local) (CT c Cβ C : ℝ) (Λ : ℕ) : Prop :=
  ∀ ε, 0 < ε → ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, HT1at D CT c Cβ ε μ L → I5at D C ε μ L
/-- right side of (R2) -/
def R2rhs (C u0 : ℝ) (L : ℕ) : ℝ := C * (u0^((2:ℝ)/3) + u0^2) + C * (Nn L)^(-(1/4):ℝ) * Real.log (2 * Nn L)
/-- Lemma I.5 (line 1887).  `C` before `ε`; unit vectors (a "momentum vector" is a member of an orthonormal basis). -/
def I_5 (D : Local) (CT Ctr c Cβ C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, InputAt D CT Ctr c Cβ ε μ L →
    ∀ ω, Canon D L ε μ ω → ∀ u0, 0 < u0 → u0 ≤ 1/2 → mPunct D.bF ω u0 ≤ R2rhs C u0 L

/-! ## I.6 -/
/-- `(𝓛f)_x` on the torus graph -/
def lapl {L : ℕ} (f : Site L → ℝ) (x : Site L) : ℝ := ∑ j : Bool, ((f x - f (x + e1 L j)) + (f x - f (x - e1 L j)))
/-- Lemma I.6 (line 1920).  `½ gᵀ𝓛⁺g` is written with any solution of `𝓛f = g`: `½ ∑ g f`. -/
def I_6 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L →
  (∃ v : Vec (Spin L), ‖v‖ = 1 ∧ act (HX L) v = (EX L : ℂ) • v ∧ ∀ s, v s ≠ 0 → 2 * occ s = L^2) ∧
  ∀ g f : Site L → ℝ, ∑ x, g x = 0 → (∀ x, lapl f x = g x) → ∀ v : Vec (Spin L),
    (EX L - (1/2) * ∑ x, g x * f x) * ‖v‖^2 ≤ (ev v (HX L - ∑ x, (g x : ℂ) • s1 L x)).re ∧
    (EX L - (1/2) * ∑ x, g x * f x) * ‖v‖^2 ≤ (ev v (HX L - ∑ x, (g x : ℂ) • s2 L x)).re

/-! ## I.7 - I.8 -/
/-- the eight elements of the square group -/
def sq (L : ℕ) (a b c : Bool) (x : Site L) : Site L :=
  let y : Site L := if c then (x.2, x.1) else x
  ((if a then -y.1 else y.1), (if b then -y.2 else y.2))
def Axial {L : ℕ} [NeZero L] (ρ : SOp L) : Prop := ∀ s s', ρ s s' ≠ 0 → occ s = occ s'
def flipS {L : ℕ} (s : Spin L) : Spin L := fun x => !s x
/-- a **symmetric** spin state (I.4) -/
structure Symm {L : ℕ} [NeZero L] (σ : SOp L) : Prop where
  st : IsState σ
  trans : TransInv σ
  square : ∀ a b c, permS (sq L a b c) σ = σ
  axial : Axial σ
  creal : ∀ s s', conj (σ s s') = σ s s'
  flip : ∀ s s', σ (flipS s) (flipS s') = σ s s'
/-- excess per site -/
def exc {L : ℕ} [NeZero L] (σ : SOp L) : ℝ := ((ex σ (HX L)).re - EX L) / Nn L
def gam {L : ℕ} (q : Site L) : ℝ := (Real.cos (pj q false) + Real.cos (pj q true)) / 2
def dq {L : ℕ} (q : Site L) : ℝ := 4 * (1 - gam q)
/-- `v(q) = ∑_r cos(q·r) σ(S¹_0 S¹_r)`; every real mode with momentum `±q` has this value of `v_j`, so `∑_j` is `∑_q`. -/
def vq {L : ℕ} [NeZero L] (σ : SOp L) (q : Site L) : ℝ := ∑ r : Site L, Real.cos (pdot q r) * (ex σ (s1 L 0 * s1 L r)).re
def eσ {L : ℕ} [NeZero L] (σ : SOp L) : ℝ := -(ex σ (HX L)).re / Nn L
def zσ {L : ℕ} [NeZero L] (σ : SOp L) : ℝ := (ex σ (s3 L 0 * s3 L (e1 L false))).re
def perp {L : ℕ} (y : Site L) : Site L := (-y.2, y.1)
def Zy {L : ℕ} (y q : Site L) : ℝ := (Real.cos (pdot q y) + Real.cos (pdot q (perp y))) / 2
/-- the real modes of I.4 -/
def IsMode {L : ℕ} (q : Site L) (f : Site L → ℝ) : Prop :=
  (q = -q ∧ f = fun x => Real.cos (pdot q x) / Real.sqrt (Nn L)) ∨
  (q ≠ -q ∧ ((f = fun x => Real.sqrt (2 / Nn L) * Real.cos (pdot q x)) ∨ f = fun x => Real.sqrt (2 / Nn L) * Real.sin (pdot q x)))
/-- `O_f = ∑ f(x) S¹_x` -/
def Of {L : ℕ} [NeZero L] (f : Site L → ℝ) : SOp L := ∑ x, (f x : ℂ) • s1 L x
/-- Lemma I.7 (line 1956).  `L ≥ 4` added: for `L = 2` there are not `2N` edges. -/
def I_7 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ (σ : SOp L) (δ : ℝ), Symm σ → exc σ ≤ δ →
  4 / Nn L * ∑ q, vq σ q = 1 ∧ 4 / Nn L * ∑ q, gam q * vq σ q = eσ σ ∧
  (∀ q, (ex σ ((bp (bS L) q)ᴴ * bp (bS L) q)).re = 2 / Nn L * vq σ q) ∧
  (∀ q f, IsMode q f → (ex σ (Of f * Of f)).re = vq σ q ∧
    (ex σ (brk (Of f) (brk (HX L) (Of f)))).re = eσ σ - 4 * zσ σ * gam q) ∧
  1/2 - δ ≤ eσ σ ∧ eσ σ ≤ 1 ∧ |4 * zσ σ| ≤ eσ σ + 2 * δ ∧
  ∀ y, y ≠ 0 → 2 * (ex σ ((bS L 0)ᴴ * bS L y)).re = 4 / Nn L * ∑ q, Zy y q * vq σ q
/-- left side of (I19), (I24), (I25) -/
def scal {L : ℕ} [NeZero L] (G : Site L → ℝ) (s : ℝ) : ℝ :=
  (Nn L)⁻¹ * ∑ q, if |gam q| < 1 then G q * (1 + s * gam q) / Real.sqrt (1 - gam q ^ 2) else 0
/-- Lemma I.8 (line 1972) -/
def I_8 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 10^7 ≤ Nn L → ∀ (σ : SOp L) (δ : ℝ), Symm σ → exc σ ≤ δ →
  0 < δ → δ ≤ 1e-26 → ∀ G : Site L → ℝ, (∀ q, 0 ≤ G q ∧ G q ≤ 2) → (∀ q, G (-q) = G q) → G 0 = 0 →
    (∀ q, q ≠ 0 → 10^6 * δ * G q / (2 * dq q) ≤ 1e-6) → ∀ B, B ≤ 1 →
      (let s := (1 - 4 * zσ σ / (eσ σ + 2 * δ)) / 2
       0 ≤ s ∧ s ≤ 1 ∧ (scal G s ≤ B → 4 / Nn L * ∑ q, G q * vq σ q ≤ B * Real.sqrt (eσ σ) + 4e-5))

/-! ## I.9, I.10 -/
def G9 {L : ℕ} (q : Site L) : ℝ := max (3/8 + 5/8 * gam q) 0
def Gy {L : ℕ} (y q : Site L) : ℝ := max (3/8 + 5/8 * gam q - Zy y q) 0
/-- Lemma I.9 (line 2005) -/
def I_9 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 2 * 10^10 + 6 < L → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → scal (L := L) G9 s ≤ 0.885
/-- Lemma I.10 (line 2015) -/
def I_10 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ y : Site L, y ≠ 0 → 10^18 ≤ L → 1000 * dinf y ≤ L →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → scal (Gy y) s ≤ 0.9321

/-! ## I.11, I.12 -/
/-- Lemma I.11 (line 2025) -/
def I_11 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → 10^11 ≤ L → ∀ u0 : ℝ, 0 < u0 → u0 ≤ 1e-13 →
  ∀ σ : SOp L, Symm σ → exc σ ≤ u0^3 → 0.0305 ≤ mDisk (bS L) σ u0
/-- Lemma I.12 (line 2034); `0 < δ` made visible in (a) -/
def I_12 : Prop := ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (σ : SOp L) (δ : ℝ) (y : Site L), Symm σ → exc σ ≤ δ → y ≠ 0 →
  10^18 ≤ L → 1000 * dinf y ≤ L →
  (0 < δ → δ ≤ 1e-26 → (dinf y : ℝ) ≤ 1e-6 / Real.sqrt δ → 0.0137 ≤ (ex σ ((bS L 0)ᴴ * bS L y)).re) ∧
  ∀ u0, 0 < u0 → u0 ≤ 1e-13 → δ ≤ u0^3 → 0.0137 - 2 * mPunct (bS L) σ u0 ≤ (ex σ ((bS L 0)ᴴ * bS L y)).re

/-! ## I.13, I.14 -/
/-- average over the symmetry group of I.4: rotations about axis 3 remove the entries between different counts -/
def avgS {L : ℕ} [NeZero L] (ρ : SOp L) : SOp L :=
  let ρ0 : SOp L := fun s s' => if occ s = occ s' then ρ s s' else 0
  let ρ1 : SOp L := ((Nn L * 8 : ℝ) : ℂ)⁻¹ • ∑ a : Site L, ∑ i : Bool × Bool × Bool, permS (fun x => sq L i.1 i.2.1 i.2.2 x + a) ρ0
  let ρ2 : SOp L := fun s s' => (ρ1 s s' + conj (ρ1 s s')) / 2
  fun s s' => (ρ2 s s' + ρ2 (flipS s) (flipS s')) / 2
/-- Lemma I.13 (line 2051); `q̄` bounded through I.3 -/
def I_13 (D : Local) (Ctr C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, |μ| ≤ 1 → TrialAt D Ctr ε μ L →
    ∀ ρ, IsRhoT D L ε μ ρ → let σ := avgS (fill D ρ)
      Symm σ ∧ exc σ ≤ C * ε ∧
      (∀ u, 0 < u → |mDisk (bS L) σ u - mDisk D.bF ρ u| ≤ C * ε^2 * ε ∧
        |mPunct (bS L) σ u - mPunct D.bF ρ u| ≤ C * ε^2 * ε ∧ |mZero (bS L) σ - mZero D.bF ρ| ≤ C * ε^2 * ε) ∧
      ∀ y, y ≠ 0 → (ex σ ((bS L 0)ᴴ * bS L y)).re =
        (1/8) * ∑ i : Bool × Bool × Bool, (ex ρ ((D.bF 0)ᴴ * D.bF (sq L i.1 i.2.1 i.2.2 y))).re
/-- `D_x` on the torus -/
def Dt (L : ℕ) [NeZero L] (x : Site L) : FOp L := Dop (oT L) x
/-- first quantity of (Y6): `N⁻² ρ_L(|∑ D_x|²)` -/
def ord1 {L : ℕ} [NeZero L] (ρL : FOp L) : ℝ := ((Nn L)^2)⁻¹ * (ex ρL ((∑ x, Dt L x)ᴴ * ∑ x, Dt L x)).re
/-- `Re ρ_L(D_0†D_y)` -/
def corr {L : ℕ} [NeZero L] (ρL : FOp L) (y : Site L) : ℝ := (ex ρL ((Dt L 0)ᴴ * Dt L y)).re
/-- Lemma I.14 (line 2060), for the pair `ρ_L`, `ρ̃ = U ρ_L U†` -/
def I_14 (D : Local) (Ctr C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ μ, |μ| ≤ 1 → TrialAt D Ctr ε μ L →
    ∀ ρL, IsRhoL D L ε ρL → let ρ := Urot D L ε * ρL * (Urot D L ε)ᴴ
      IsRhoT D L ε μ ρ ∧
      (∀ y, y ≠ 0 → ‖ex ρL ((Dt L 0)ᴴ * Dt L y) - ((D.dstar^2 : ℝ):ℂ) * ex ρ ((D.bF 0)ᴴ * D.bF y)‖ ≤ C * ε) ∧
      D.dstar^2 / 2 - C * ε ≤ corr ρL 0 ∧
      D.dstar^2 * mZero D.bF ρ - C * ε - 64 / Nn L ≤ ord1 ρL ∧
      ∀ a b c y, ex ρL ((Dt L 0)ᴴ * Dt L (sq L a b c y)) = ex ρL ((Dt L 0)ᴴ * Dt L y)

/-! ## I.15, I.16 -/
/-- Lemma I.15 (line 2074) for a sequence of tori -/
def I_15 : Prop := ∀ (Lk : ℕ → ℕ) (nz : ∀ k, NeZero (Lk k)) (σ : ∀ k, SOp (Lk k)) (y : ∀ k, Site (Lk k)),
  (∀ k, Even (Lk k)) → Filter.Tendsto Lk Filter.atTop Filter.atTop → (∀ k, IsState (σ k)) → (∀ k, TransInv (σ k)) →
  Filter.Tendsto (fun k => exc (σ k)) Filter.atTop (nhds 0) →
  (∀ η > 0, ∃ u > 0, ∀ᶠ k in Filter.atTop, mPunct (bS (Lk k)) (σ k) u ≤ η) →
  Filter.Tendsto (fun k => dinf (y k)) Filter.atTop Filter.atTop →
  Filter.Tendsto (fun k => ex (σ k) ((bS (Lk k) 0)ᴴ * bS (Lk k) (y k)) - (mZero (bS (Lk k)) (σ k) : ℂ)) Filter.atTop (nhds 0)

/-- what Part H has to deliver to Theorem I.16: for each small `ε` and all large even `L`, one slope with both inputs,
constants before `ε`. -/
def HInput (D : Local) (CT Ctr c Cβ εH : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < εH → ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∃ μ, InputAt D CT Ctr c Cβ ε μ L
/-- conclusion of Theorem I.16 (line 2112), i.e. Theorem 0.1 plus the last sentence -/
def I_16 (D : Local) : Prop :=
  (∃ εs > 0, ∀ ε, 0 < ε → ε < εs →
    (∀ a < (0.21:ℝ), ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ ρL, IsRhoL D L ε ρL → a ≤ ord1 ρL) ∧
    (∀ a < (0.09:ℝ), ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L → ∀ ρL, IsRhoL D L ε ρL → ∀ y, a ≤ corr ρL y)) ∧
  ∃ (R : ℕ) (εss : ℝ), 0 < εss ∧ ∀ ε, 0 < ε → ε < εss → ∀ a < (0.21:ℝ), ∃ Λ : ℕ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → Λ ≤ L →
    ∀ ρL, IsRhoL D L ε ρL → ∀ y, R ≤ dinf y → a ≤ corr ρL y
end FH.HI
