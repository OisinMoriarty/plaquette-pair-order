/-
FH.DX_Torus: Lemmas D.9, D.10, D.11, D.12, Operation B (D13) and D.13.3 of the working text.md (lines 3258-3313, 3356-3361).
Laws on the torus with a random placement, the record of the cut box, repeated cells and blocks. Statements, and the
elementary checks that they are not vacuous by construction. Line numbers are v19's.
-/
import FH.DX_Stmt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette)

/-! ## Laws on the torus -/

/-- a history on the torus: initial word and timed events -/
abbrev THist := Word × List (ℝ × FreeEvent)
def THist.timed (m : ℕ) (h : THist) : List Timed := chron (h.2.map fun e => ⟨e.1, unitsT m e.2, false⟩)
def THist.word (m : ℕ) (h : THist) (t : ℝ) : Word := wordAt h.1 (h.timed m) t

open Classical in
/-- periodic integral of a test `F ≥ 0`; `Zper` is the case `F = 1` (`ZperF_one`) -/
def ZperF (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) (F : THist → ℝ≥0∞) : ℝ≥0∞ :=
  let Q := cubeBox (m / b₀)
  ∑ w : {x // x ∈ Q.sites} → Letter, ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n,
    let w₀ : Word := fun x => if h : x ∈ Q.sites then w ⟨x, h⟩ else .e
    let l := chron (List.ofFn fun i => ⟨ts i, unitsT m (ev i), false⟩)
    (if (∀ i, ∃ x h a b' a' b'', ev i = .move x h a b' a' b'' ∧ x ∈ Q.sites ∧ ordMove a b' a' b'' = true) ∧
        run l w₀ = some w₀ then
      ENNReal.ofReal ((P.τ / 2) ^ n * Real.exp (P.τ * P.μ * occupation Q w₀ l +
        ∑ i, b i * current P Q ev (occupation Q w₀ l) i + Ψ m ⟨w₀, l⟩))
    else 0) * F (w₀, List.ofFn fun i => (ts i, ev i))

theorem ZperF_one (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (b : V3_D) :
    ZperF P Ψ m b (fun _ => 1) = Zper P Ψ m b := by
  unfold ZperF Zper; simp only [mul_one]

/-- integrated current of a torus history: displacements of the oriented bonds, centred occupation -/
def curT (P : Params) (m : ℕ) (h : THist) : V3_D :=
  let Q := cubeBox (m / b₀)
  let disp (hor : Bool) : ℝ := (h.2.map fun e => match e.2 with
    | .move _ h' a _ a' _ => if h' = hor then ((a.n - a'.n : ℤ) : ℝ) else 0
    | .pin .. => 0).sum
  ![disp true, disp false, occupation Q h.1 (h.timed m) - P.ν * Q.vol]

/-- measurable event -/
def EvMeas (E : THist → Prop) : Prop := ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent),
  MeasurableSet {ts : Fin n → ℝ | E (w, List.ofFn fun i => (ts i, ev i))}
open Classical in
def ind (E : THist → Prop) : THist → ℝ≥0∞ := fun h => if E h then 1 else 0

/-- mean over the placements: spatial shifts on `b₀ℤ` in one period, uniform real time shift -/
def meanPl (m : ℕ) (f : Site × ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  (∑ i ∈ Finset.range (m / b₀), ∑ j ∈ Finset.range (m / b₀),
    ∫⁻ t in Set.Ico (0 : ℝ) m, f (((b₀ * i : ℕ), (b₀ * j : ℕ)), t)) / ENNReal.ofReal (((m / b₀ : ℕ) : ℝ) ^ 2 * m)

/-! ## The cut box and its record -/

/-- the cut box at placement `y` -/
def cutBox (m : ℕ) (hm : 0 < m) (y : Site × ℝ) : Box where
  x1 := y.1.1
  x2 := y.1.2
  L1 := m
  L2 := m
  t0 := y.2
  len := m
  s := m
  ph := ⟨y.1, false, false, false⟩
  hlen := by exact_mod_cast hm

def liftZ (m : ℕ) (o x : ℤ) : ℤ := o + (x - o) % m
def liftR (m : ℕ) (o t : ℝ) : ℝ := t - m * ⌊(t - o) / m⌋

/-- the two inner half-actions of a move that crosses a spatial face of the cut box, at one common time -/
def cutActs (m : ℕ) (y : Site × ℝ) (e : ℝ × FreeEvent) : List Action :=
  match e.2 with
  | .move x hor a b a' b' =>
    let u : Site := (liftZ m y.1.1 x.1, liftZ m y.1.2 x.2)
    let v : Site := (liftZ m y.1.1 (nbr x hor).1, liftZ m y.1.2 (nbr x hor).2)
    let t := liftR m y.2 e.1
    if v = nbr u hor then []
    else if hor then [⟨t, ⟨u, a, a'⟩, .x1hi, ((u.2 : ℝ), t), .half⟩, ⟨t, ⟨v, b, b'⟩, .x1lo, ((v.2 : ℝ), t), .half⟩]
    else [⟨t, ⟨u, a, a'⟩, .x2hi, ((u.1 : ℝ), t), .half⟩, ⟨t, ⟨v, b, b'⟩, .x2lo, ((v.1 : ℝ), t), .half⟩]
  | .pin .. => []

/-- the word on the time section, seen in the cut box -/
def cutWord (m : ℕ) (y : Site × ℝ) (h : THist) : Word :=
  fun x => h.word m (liftR m 0 y.2) (x.1 % m, x.2 % m)

def cutRec (m : ℕ) (y : Site × ℝ) (h : THist) : Record :=
  ⟨cutWord m y h, cutWord m y h, (h.2.map (cutActs m y)).flatten⟩

/-- net counts of the cut record vanish on the temporal faces by construction -/
theorem cutRec_words (m : ℕ) (y : Site × ℝ) (h : THist) : (cutRec m y h).wlo = (cutRec m y h).whi := rfl

/-! ## Lemma D.9 -/

/-- expectation of a test of the cut record under the law `μ` (history and placement), times the mass -/
def meanCut (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m) (w : V3_D) (E : THist → Prop)
    (X : Box → Record → ℝ) : ℝ≥0∞ :=
  meanPl m fun y => ZperF P Ψ m w fun h => ind E h * ENNReal.ofReal (X (cutBox m hm y) (cutRec m y h))

/-- aperture `q' = exp(-c₀'d^{4σ})`, `c₀' = (2K²)^{-4σ}` (Lemma F.8, D.10.3) -/
def qpr (P : Params) (d : ℝ) : ℝ := Real.exp (-((2 * (P.K : ℝ) ^ 2) ^ (-(4 * P.σ)) * d ^ (4 * P.σ)))

/-- number of moves in the unit cell of site `x` (first site) and time `[k,k+1)` -/
def cellMoves (h : THist) (x : Site) (k : ℕ) : ℕ :=
  (h.2.filter fun e : ℝ × FreeEvent => decide ((e.2.units.head?.map (·.x)) = some x ∧ (k : ℝ) ≤ e.1 ∧ e.1 < (k : ℝ) + 1)).length

/-- gaps of a list of times on a circle of length `m` -/
def cycGaps (m : ℝ) (l : List ℝ) : List ℝ := gaps l ++ match (l.mergeSort (fun a b => decide (a ≤ b))).head?, (l.mergeSort (fun a b => decide (a ≤ b))).getLast? with
  | some x, some y => [x + m - y] | _, _ => []

/-- the conclusions of Lemma D.9 that the text uses (in D.10.3), for one law: (F11), (F12) with cyclic gaps and the planes
of the cut box, (F19), (F26), (F27). -/
def D9Concl (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m) (w : V3_D) (E : THist → Prop) (A' C : ℝ) : Prop :=
  let Z := ZperF P Ψ m w (ind E)
  let d : ℝ := m
  ZperF P Ψ m w (fun h => ind E h * ENNReal.ofReal (h.2.length : ℝ)) ≤ ENNReal.ofReal (C * d ^ 3) * Z ∧
  ZperF P Ψ m w (fun h => ind E h * ENNReal.ofReal (∑ x ∈ (cubeBox (m / b₀)).sites, ∑ k ∈ Finset.range m,
      if d ^ (2 * P.σ) < (cellMoves h x k : ℝ) then (cellMoves h x k : ℝ) * Real.log (cellMoves h x k) else 0)) ≤
    ENNReal.ofReal (C * d ^ (2 * P.δ) * A') * Z ∧
  ZperF P Ψ m w (fun h => ind E h * ENNReal.ofReal (((cycGaps d (h.2.map (·.1))).map fun g => logp (qpr P d / g)).sum)) ≤
    ENNReal.ofReal (C * d ^ (2 * P.δ) * A') * Z ∧
  ∀ j ≤ lastLevel P.B d, let r := d / 2 ^ j
    meanCut P Ψ m hm w E (fun Q lam => ∑ T ∈ tilesAt j, r ^ 3 * hfun (flux P Q lam T / r ^ 2)) ≤
      ENNReal.ofReal (C * (r / d * A' + d ^ 2 * r ^ P.σ)) * Z ∧
    meanCut P Ψ m hm w E (fun Q lam => ∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = true),
        open Classical in if ¬ Mobile (T.sites Q) lam.whi ∨ P.h₀ * r ^ 2 ≤ |(NP Q lam.whi T : ℝ) - P.ν * (T.sites Q).card|
          then r ^ 3 else 0) ≤ ENNReal.ofReal (C * (d ^ (3 * P.δ) * (r / d) * A' + d ^ 2 * r ^ P.σ)) * Z ∧
    meanCut P Ψ m hm w E (fun Q lam => ∑ T ∈ (tilesAt j).filter (fun T => T.f.temporal = false),
        open Classical in if Bad P P.h₀ Q lam T then r ^ 3 else 0) ≤
      ENNReal.ofReal (C * (1 + Real.log d) ^ 2 * (d ^ (3 * P.δ) * (r / d) * A' + d ^ (2 + 5 * P.σ))) * Z

/-- **Lemma D.9 (transfer to the torus)**, line 3258. "Restricted to an event" = a measurable event `E`; "log mass at least
`p|T_d| - A`". `C₁` is the `C` of the lower bound on `A`, `C₂` of the upper bound. The part  (tests 2, 3, 4, 6, 7)
is stated in D.10.3, which is where it is used. -/
def D_9 (Ψ : State → ℕ → History → ℝ) : Prop := ∃ C₁ : ℝ, ∀ C₂ : ℝ, ∃ C d₀ : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ c S →
  SPrior_D A c S D → ∀ (m : ℕ) (hm : 0 < m), b₀ ∣ m → d₀ ≤ m → (m : ℝ) ≤ (1 - c.cgap) * D → ∀ w : V3_D,
  Real.sqrt (V3_D.sq w) ≤ 1 / 2 → ∀ (E : THist → Prop) (A' : ℝ), EvMeas E →
    C₁ * V3_D.sq w * (m : ℝ) ^ 3 + (m : ℝ) ^ (2 + S.P.σ) ≤ A' → A' ≤ C₂ * (m : ℝ) ^ 3 →
    lower (S.P.p * (m : ℝ) ^ 3 - A') (ZperF S.P (Ψ S) m w (ind E)) → D9Concl S.P (Ψ S) m hm w E A' C

/-! ## Lemma D.10 -/

/-- `γ' = (1-ρ)/2`, `ρ = 20σ` -/
def γp (P : Params) : ℝ := (1 - 20 * P.σ) / 2
def velT (P : Params) (a : ℝ) (m : ℕ) (h : THist) : V3_D := fun i => curT P m h i / (a * (m : ℝ) ^ 3)

/-- **D.10.1**, line 3268: every full section carries net flux `a v_i V/ℓ_i = X_i/d`. Sections = the faces of all cut
boxes. For histories in the support of the integral: inside the torus and closed. -/
def D_10_1 : Prop := ∀ (P : Params) (m : ℕ) (hm : 0 < m), b₀ ∣ m → ∀ (h : THist),
  (∀ e ∈ h.2, 0 < e.1 ∧ e.1 < m ∧ ∃ x hor a b a' b', e.2 = .move x hor a b a' b' ∧ x ∈ (cubeBox (m / b₀)).sites ∧
    ordMove a b a' b' = true) → (h.2.map (·.1)).Nodup →
  (∃ v, run (h.timed m) h.1 = some v ∧ ∀ x ∈ (cubeBox (m / b₀)).sites, v x = h.1 x) →
  ∀ y : Site × ℝ, (∀ e ∈ h.2, e.1 ≠ liftR m 0 y.2) → ∀ f : Face,
    flux P (cutBox m hm y) (cutRec m y h) ⟨f, 0, 0, 0⟩ = f.dot (curT P m h) / m

/-- the torus and the amplitude of the setting of D.10: `a = a₀ d^{-γ'}` with `a₀ ∈ [κ, 1/κ]` -/
structure Set10 (S : State) (D κ : ℝ) (m : ℕ) (a : ℝ) : Prop where
  ok : SOk P₀ c S
  prior : SPrior_D A c S D
  tori : Tori G14 c S D
  dvd : b₀ ∣ m
  pos : 0 < m
  le : (m : ℝ) ≤ (1 - c.cgap) * D
  amp : κ * (m : ℝ) ^ (-(γp S.P)) ≤ a ∧ a ≤ κ⁻¹ * (m : ℝ) ^ (-(γp S.P))

/-- the event of D.10.2 -/
def Ev10 (P : Params) (cp C' M₀ a : ℝ) (m : ℕ) (u : V3_D) : THist → Prop := fun h =>
  cp * M₀ / 2 ≤ dot3_D u (velT P a m h) ∧ Real.sqrt (V3_D.sq (velT P a m h)) ≤ C' * M₀

/-- **D.10.2**, line 3269. `M₀`, the net and `C_H` are chosen from `H_v` alone, before the range `κ` of `a₀` (line 3376:
"`M_g` enters Lemma D.10 only through `a₀`"). The last two clauses: hull property, and removal of the tilt. -/
def D_10_2 (Ψ : State → ℕ → History → ℝ) : Prop := ∃ cp > 0, ∃ C' : ℝ, ∀ Hv > 0, ∃ M₀ > 0, ∃ (N : ℕ) (u : Fin N → V3_D),
  (∀ k, V3_D.sq (u k) = 1) ∧ (∀ v : Fin N → V3_D, (∀ k, cp * M₀ / 2 ≤ dot3_D (u k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ C' * M₀) →
    {x : V3_D | V3_D.sq x ≤ Hv ^ 2} ⊆ convexHull ℝ (Set.range v)) ∧
  ∃ cc > 0, ∃ CH : ℝ, ∀ κ > 0, ∃ d₀ : ℝ, ∀ S D m a, Set10 A G14 P₀ c S D κ m a → d₀ ≤ m → ∀ k,
    let T := a ^ 2 * (m : ℝ) ^ 3
    ZperF S.P (Ψ S) m ((a * M₀) • u k) (ind fun h => ¬ Ev10 S.P cp C' M₀ a m (u k) h) ≤
      ENNReal.ofReal (Real.exp (-(cc * M₀ ^ 2 * T))) * Zper S.P (Ψ S) m ((a * M₀) • u k) ∧
    ∀ E : THist → Prop, EvMeas E → ENNReal.ofReal (Real.exp (-(CH * T))) *
        ZperF S.P (Ψ S) m ((a * M₀) • u k) (ind fun h => E h ∧ Ev10 S.P cp C' M₀ a m (u k) h) ≤
      ZperF S.P (Ψ S) m 0 (ind fun h => E h ∧ Ev10 S.P cp C' M₀ a m (u k) h)

open Classical in
/-- the bounds listed in D.10.3 on the data of the six faces, each spatial face separately in the plane test ("for each raw
face separately", line 3285); `q` is `q'` in D.10.3 and `q'/2` in D.11; `gl` bounds the gap sum of each face. -/
structure FaceBounds (P : Params) (CH a : ℝ) (m : ℕ) (q : ℝ) (Q : Box) (lam : Record) : Prop where
  trace : ∑ T ∈ allTiles P.B Q, T.width Q ^ 3 * hfun (flux P Q lam T / T.width Q ^ 2) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3)
  bigbad : ∀ T ∈ allTiles P.B Q, Bad P P.h₀ Q lam T → T.width Q < (m : ℝ) ^ (1 - 14 * P.σ)
  badvol : ∑ T ∈ (allTiles P.B Q).filter (Bad P P.h₀ Q lam), T.width Q ^ 3 ≤
    (m : ℝ) ^ (-(9 * P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)
  t7 : ∑ T ∈ (allTiles P.B Q).filter (fun T => T.width Q ≤ 3 * (m : ℝ) ^ (1 - 14 * P.σ)),
    T.width Q * max 0 (KP Q lam T - P.C₀ * Q.s ^ (2 * P.σ) * T.width Q ^ 2) ≤ (m : ℝ) ^ (-(9 * P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)
  cnt : (lam.acts.length : ℝ) ≤ (m : ℝ) ^ (2 + 3 * P.σ)
  plane : ∀ b ∈ lam.acts, ∀ k ≤ 2 ^ lastLevel P.B Q.s, q ≤ |b.t - tplane Q (lastLevel P.B Q.s) k|
  gap : ∀ f, ((gaps ((lam.acts.filter fun b => b.f = f).map (·.t))).map fun g => logp (q / g)).sum ≤
    (m : ℝ) ^ P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m

/-- **D.10.3**, line 3270. Probability bounded below: at least `9/10` for constants chosen large (D.13.3 uses that the failure
probability can be made small: `C_H` depends on `ε_f`). The gap clause of `FaceBounds` is per face and non-cyclic, which is
weaker than the text's cyclic sum over the whole torus list; D.11 needs the cyclic one, so it is added (with the larger of the two gap terms of an event in place of their sum: a factor 2). -/
def D_10_3 (Ψ : State → ℕ → History → ℝ) (cp C' M₀ : ℝ) (N : ℕ) (u : Fin N → V3_D) : Prop :=
  ∀ εf > 0, ∃ CH : ℝ, ∀ κ > 0, ∃ d₀ : ℝ, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → d₀ ≤ m → ∀ k,
    meanPl m (fun y => ZperF S.P (Ψ S) m ((a * M₀) • u k) (ind fun h => ¬ (Ev10 S.P cp C' M₀ a m (u k) h ∧
      FaceBounds S.P CH a m (qpr S.P m) (cutBox m hs.pos y) (cutRec m y h) ∧
      ((h.2.filter fun e => !(cutActs m y e).isEmpty).map fun e =>
        ((h.2.filter fun e' => decide (e'.1 ≠ e.1)).map fun e' => logp (qpr S.P m / |liftR m (e.1 - m / 2) e'.1 - e.1|)).foldr max 0).sum ≤
        (m : ℝ) ^ S.P.σ * (a ^ 2 * (m : ℝ) ^ 3) / m))) ≤
      ENNReal.ofReal εf * Zper S.P (Ψ S) m ((a * M₀) • u k)

/-! ## Lemma D.11: the repeatable cell -/

/-- one cut event: orientation, the two inner sites, labels, dyadic interval `[lo, lo+len)` -/
structure CutEv where
  hor : Bool
  xhi : Site
  xlo : Site
  a : Letter
  a' : Letter
  b : Letter
  b' : Letter
  lo : ℝ
  len : ℝ

/-- the middle half `I'` -/
def CutEv.mid (e : CutEv) : Set ℝ := Set.Icc (e.lo + e.len / 4) (e.lo + 3 * e.len / 4)
def CutEv.fhi (e : CutEv) : Face := if e.hor then .x1hi else .x2hi
def CutEv.flo (e : CutEv) : Face := if e.hor then .x1lo else .x2lo
def CutEv.actHi (e : CutEv) (t : ℝ) : Action := ⟨t, ⟨e.xhi, e.a, e.a'⟩, e.fhi, faceFoot e.fhi e.xhi t, .half⟩
def CutEv.actLo (e : CutEv) (t : ℝ) : Action := ⟨t, ⟨e.xlo, e.b, e.b'⟩, e.flo, faceFoot e.flo e.xlo t, .half⟩

/-- the record `𝔯` of a cell at placement `y`: the end word and the cut events -/
structure CellRec where
  y : Site × ℝ
  w : Word
  n : ℕ
  ev : Fin n → CutEv

/-- boundary data with independent times for the two halves -/
def CellRec.data (r : CellRec) (t t' : Fin r.n → ℝ) : Record :=
  ⟨r.w, r.w, (List.ofFn fun i => (r.ev i).actHi (t i)) ++ List.ofFn fun i => (r.ev i).actLo (t' i)⟩
def CellRec.times (r : CellRec) : Set (Fin r.n → ℝ) := {t | ∀ i, t i ∈ (r.ev i).mid}
def CellRec.forbidden (r : CellRec) : Set ℝ := {t | ∃ i, (r.ev i).lo ≤ t ∧ t < (r.ev i).lo + (r.ev i).len}

/-- boundary site of a box -/
def Box.bsite (Q : Box) (x : Site) : Prop :=
  x.1 = Q.x1 ∨ x.1 = Q.x1 + Q.L1 - 1 ∨ x.2 = Q.x2 ∨ x.2 = Q.x2 + Q.L2 - 1
open Classical in
/-- open potential with the terms that read boundary sites deleted -/
def PhiDel (Φ : Potential) (Q : Box) (h : History) : ℝ :=
  ∑' X, if Q.inside X ∧ ∀ z ∈ X, ¬ Q.bsite z.1 then Φ X h else 0

/-- kernel without internal event at times in `N` -/
def kernelNo (P : Params) (Φ : History → ℝ) (Q : Box) (lam : Record) (N : Set ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ∑' ev : Fin n → FreeEvent, ∫⁻ ts in simplex Q n ∩ {ts | ∀ i, ts i ∉ N},
    weight P 0 0 Φ Q lam.wlo lam.whi lam.timed ts ev

/-- it is a restriction of the kernel -/
theorem kernelNo_le (P : Params) (Φ : History → ℝ) (Q : Box) (lam : Record) (N : Set ℝ) :
    kernelNo P Φ Q lam N ≤ Zcirc P 0 0 Φ Q lam :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ => lintegral_mono_set Set.inter_subset_left

/-- `𝔯` is a repeatable cell of side `m`, amplitude `a`, velocity `v` with constant `CH`, up to `ε T`: geometry, dyadic
intervals, disjoint; (D9) for every independent choice of the two halves; the bounds of D.10.3 with `q'/2`; the section
fluxes of D.10.1; even total parity is NOT claimed for one copy. -/
structure CellRecOk (S : State) (CH a ε : ℝ) (m : ℕ) (hm : 0 < m) (v : V3_D) (r : CellRec) : Prop where
  geo : ∀ i, let e := r.ev i; let Q := cutBox m hm r.y
    e.xhi ∈ Q.sites ∧ e.xlo ∈ Q.sites ∧ faceDepth Q e.fhi e.xhi 0 = 0 ∧ faceDepth Q e.flo e.xlo 0 = 0 ∧
    (if e.hor then e.xhi.2 = e.xlo.2 else e.xhi.1 = e.xlo.1) ∧ ordMove e.a e.b e.a' e.b' = true ∧
    0 < e.len ∧ Q.t0 ≤ e.lo ∧ e.lo + e.len ≤ Q.t1 ∧ ∃ k i : ℤ, e.len = (2 : ℝ) ^ k ∧ e.lo = r.y.2 + i * (2 : ℝ) ^ k
  disj : ∀ i j, i ≠ j → (r.ev i).lo + (r.ev i).len ≤ (r.ev j).lo ∨ (r.ev j).lo + (r.ev j).len ≤ (r.ev i).lo
  short : ∑ i, Real.log (1 / (r.ev i).len) ≤ ε * (a ^ 2 * (m : ℝ) ^ 3)
  d9 : ∀ t ∈ r.times, ∀ t' ∈ r.times, lower (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3))
    (kernelNo S.P (PhiDel S.Φ (cutBox m hm r.y)) (cutBox m hm r.y) (r.data t t') r.forbidden)
  bounds : ∀ t ∈ r.times, ∀ t' ∈ r.times,
    FaceBounds S.P CH a m (qpr S.P m / 2) (cutBox m hm r.y) (r.data t t')
  sect : ∀ t ∈ r.times, ∀ t' ∈ r.times, ∀ f : Face,
    flux S.P (cutBox m hm r.y) (r.data t t') ⟨f, 0, 0, 0⟩ = a * f.dot v * (m : ℝ) ^ 2

/-- **Lemma D.11** (line 3281) together with **D.13.3** (line 3304): records for all directions `u_k` with one common phase.
Residues `o` of the spatial shifts modulo the period are prescribed; the set `Θ` of good time phases modulo `c_P` has
relative measure at least `4/5`. D.11 alone is the case of one direction and one phase. `cp, C', M₀` as in D.10.2.
Prescribed by the text for the interval: Lemma B.15; here only what is used of it (dyadic, disjoint, cost `short`).
`C_H` before `k₀` (line 3376). MODEL: dyadic relative to the time origin of the cut box (the text: dyadic intervals of an interval of length `ℓ`). -/
def D_13_3 (cp C' M₀ : ℝ) (N : ℕ) (u : Fin N → V3_D) : Prop := ∃ CH > 0, ∀ k₀', KOk P₀ c k₀' →
  ∀ κ > 0, ∀ ε > 0, ∃ d₀ : ℝ, ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m → ∀ o : ℤ × ℤ,
  ∃ Θ : Set ℝ, MeasurableSet Θ ∧ Θ ⊆ Set.Ico 0 c.cP ∧ ENNReal.ofReal (4 / 5 * c.cP) ≤ volume Θ ∧
    ∀ θ ∈ Θ, ∃ (v : Fin N → V3_D) (r : Fin N → CellRec), ∀ k,
      (cp * M₀ / 2 ≤ dot3_D (u k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ C' * M₀) ∧
      ((b₀ * qP : ℕ) : ℤ) ∣ (r k).y.1.1 - o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (r k).y.1.2 - o.2 ∧
      (∃ i : ℤ, (r k).y.2 = θ + i * c.cP) ∧ CellRecOk S CH a ε m hs.pos (v k) (r k)

/-- **D.10.2 with D.11/D.13.3**: for every `H_v` a finite set of directions such that the hull of ANY velocities with the two
properties of D.10.2 contains the ball of radius `H_v`, and records with such velocities. -/
def D_10_13 : Prop := ∃ cp > 0, ∃ C' : ℝ, ∀ Hv > 0, ∃ M₀ > 0, ∃ (N : ℕ) (u : Fin N → V3_D),
  (∀ v : Fin N → V3_D, (∀ k, cp * M₀ / 2 ≤ dot3_D (u k) (v k) ∧ Real.sqrt (V3_D.sq (v k)) ≤ C' * M₀) →
    {x : V3_D | V3_D.sq x ≤ Hv ^ 2} ⊆ convexHull ℝ (Set.range v)) ∧ D_13_3 A G14 P₀ c cp C' M₀ N u

/-! ## Lemma D.12: the repeated block -/

def blockBox (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (n1 n2 n3 : ℕ) (h3 : 0 < n3) : Box where
  x1 := y.1.1
  x2 := y.1.2
  L1 := n1 * m
  L2 := n2 * m
  t0 := y.2
  len := n3 * m
  s := m
  ph := ⟨y.1, false, false, false⟩
  hlen := by have : (0 : ℝ) < m := by exact_mod_cast hm
             have : (0 : ℝ) < n3 := by exact_mod_cast h3
             positivity

def Action.shiftBy (i j : ℤ) (s : ℝ) (b : Action) : Action :=
  let u : Unit1 := ⟨(b.u.x.1 + i, b.u.x.2 + j), b.u.a, b.u.a'⟩
  ⟨b.t + s, u, b.f, faceFoot b.f u.x (b.t + s), b.kind⟩

/-- raw data of the outer faces of the block: for the copy `(i1,i2,i3)`, the half-actions on its faces that lie in outer faces
of the block, at times chosen independently for every copy and half; end words repeated periodically. -/
def CellRec.block (r : CellRec) (m n1 n2 n3 : ℕ) (tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) : Record :=
  let w : Word := fun x => r.w (liftZ m r.y.1.1 x.1, liftZ m r.y.1.2 x.2)
  ⟨w, w, (List.range n1).flatMap fun i1 => (List.range n2).flatMap fun i2 => (List.range n3).flatMap fun i3 =>
    (r.data (tt i1 i2 i3 true) (tt i1 i2 i3 false)).acts.filterMap fun b =>
      let out : Bool := match b.f with
        | .x1lo => i1 = 0 | .x1hi => i1 + 1 = n1 | .x2lo => i2 = 0 | .x2hi => i2 + 1 = n2 | _ => false
      if out then some (b.shiftBy (i1 * m) (i2 * m) (i3 * m)) else none⟩

/-- **Lemma D.12, (D10)**, line 3292, for every repeatable cell. `ε'` absorbs the interface integrals and the restored terms.
The last sentence of the statement (flux on every full face of a copy, even parity of the pair of opposite faces) is `sect` of
`CellRecOk` and an elementary count; it is not repeated. -/
def D_12 : Prop := ∀ CH κ : ℝ, 0 < κ → ∀ ε > 0, ∃ d₀ : ℝ, ∃ ε₁ > 0, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → d₀ ≤ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → ∀ (n1 n2 n3 : ℕ) (h3 : 0 < n3), 0 < n1 → 0 < n2 →
  ∀ tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ, (∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) →
    lower ((n1 * n2 * n3 : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3)))
      (Zfree S 0 .open_ (blockBox m hs.pos r.y n1 n2 n3 h3) (r.block m n1 n2 n3 tt))

/-! ## Operation B -/

/-- ports at width `d` on the outer faces of a cube of `(2^k)³` mesh cells: every `d`-tile has standard ports on its own
elementary grid and constant anchor `u T`, within `ω a` of `a v·ν`. -/
structure PortsB (Pal : Palette) (P : Params) (a ω : ℝ) (k : ℕ) (v : V3_D) (Q : Box) (lam : Record) : Prop where
  std : StdPorts Pal P Q lam
  anc : ∃ u : Tile → ℝ, (∀ T ∈ tilesAt k, |u T - a * T.f.dot v| ≤ ω * a) ∧ ∀ T ∈ tilesAt k, ∀ T' ∈ allTiles P.B Q,
    T'.f = T.f → k ≤ T'.j → T'.region Q ⊆ T.region Q → |flux P Q lam T' - u T * T'.width Q ^ 2| ≤ 4

/-- deficit (D13) -/
def errB (P : Params) (CH L a ε : ℝ) (n m : ℕ) : ℝ :=
  let d : ℝ := m; let T := a ^ 2 * d ^ 3
  n ^ 3 * (CH * T + ε * T) + CH * L * (n ^ 2 * (a ^ 2 * d ^ 3 + d ^ (2 + 20 * P.σ))) + ε * (n ^ 2 * T)

/-- **Operation B, (D13)**, line 3356. The box is a cube of `n³` mesh cells, `n = 2^k`, on the mesh of the records (same
residues). HYPOTHESIS ADDED: `k ≥ 2`, i.e. `n ≥ 4` (the text gives no condition; `n = 2` has no block and an odd `n` has no even
parity on the faces of the block). `C_H'` depends on `C_H` of the records and on the bound `Mv` of the velocities only; the class constant `k₀` comes later. -/
def OpB : Prop := ∀ CH Mv : ℝ, ∃ CB > 0, ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ ε > 0, ∀ K : ℕ, ∃ d₀ : ℝ, ∃ ε₁ > 0, ∃ ω > 0,
  ∀ k, 2 ≤ k → k ≤ K →
  ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record) (L : ℝ) (ext : Ext), ext.ok Q lam → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
    Q.len = 2 ^ k * m → Q.s = 2 ^ k * m → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1 → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2 →
    (∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) → PortsB Pal S.P a ω k v Q lam → 1 ≤ L → DR.RatioBelowv (c.kk k₀') Pal S L Q.s →
    lower (S.P.p * Q.vol - errB S.P CB L a ε (2 ^ k) m) (Zfree S 0 ext Q lam)

#print axioms ZperF_one
#print axioms kernelNo_le
end FH
