/-
FH.DX_Stmt: statements of Part D as in the working text.md with the corrections that `FH.DR_Stmt` does not contain:
D.14 with existential `k₀`; Operation A and D.8′ with the constants that must precede `k₀`; D.8 with its terminals; D.16(ii) in full.
D.17, D.17′, D.17″, D.19, D.20 are used in the repaired forms of `FH.DR_Stmt`. Exteriors are valid (`Ext.ok`). Line numbers are v19's.
-/
import FH.DR_Cite17
import FH.Fin_Balance
import FH.Fin_Tiles
import FH.R8_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH
variable (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette)

/-! ## The standing assumption, the class constant `k₀`, (P5) at one state -/

/-- the constants with another `k₀`. The text fixes `k₀` inside the proof of D.14 (line 3372), after constants that must
not depend on it; statements whose constants are used before that choice quantify over `k₀` explicitly. -/
def DConst.kk (c : DConst) (k : ℝ) : DConst := { c with k₀ := k }
/-- line 3070: `k₀ ≥ 4𝖡 + 4c_P` -/
def KOk (P : Params) (c : DConst) (k : ℝ) : Prop := 4 * (P.B : ℝ) + 4 * c.cP ≤ k

/-- , line 3088: the hypotheses `G14` of Theorem G.14 at the tori used, here at every torus whose side is a
multiple of `b₀` below `(1-c_gap)D` (the text: "small fixed fractions of the working side"). `G14` is an argument. -/
def Tori (S : State) (D : ℝ) : Prop := ∀ m : ℕ, b₀ ∣ m → 0 < m → (m : ℝ) ≤ (1 - c.cgap) * D → G14 S m

/-- standing conditions without the pressure: `Φ` is measurable in the times. Enough for D.8, D.8′ and Operation A, where `p` enters only
through the assumed bounds for smaller boxes. -/
structure MOk (P₀ : Params) (c : DConst) (S : State) : Prop extends StateOk P₀ c S where
  meas : DR.MeasOk S.Φ
/-- The price is tied either to the fixed state or to an actual model. The G.14 predicate
used in the R8 application further ties every relevant scale to the given model and prefix. -/
structure SOk (P₀ : Params) (c : DConst) (S : State) : Prop extends MOk P₀ c S where
  pres : DR.PriceOk c.str S

/-- (P5) with constant `L` for all sides `≤ D` at one state -/
def P5At (L : ℝ) (S : State) (D : ℝ) : Prop :=
  ∀ (Q : Box) (lam : Record) (v : Face → ℝ) (J : ℝ) (ext : Ext), Near c Q → (S.P.B : ℝ) ≤ Q.s → Q.s ≤ D →
    ext.ok Q lam → Regular Pal S.P Q lam v → (∀ f, |v f| ≤ J) → J ≤ c.hstar →
    lower (S.P.p * Q.vol - L * Wc S.P Q.s J) (Zfree S 0 ext Q lam)

/-- **Theorem D.14**, line 3344 (). `L_*`, `D_f⁰` and `k₀` exist, and then for all parameters with
`D_f ≥ D_f⁰`, S-prior(D) and the standing assumption, (P5) holds. Deviations: `𝖡 ≤ s` (the statement omits it, the proof has
it); zero field; all exterior conventions; `k₀` is existential (line 3070 fixes it in the proof). "Allowed by §0.5 and §C.4"
is what `StateOk`, `SPrior_D` and `G14` say. -/
def D_14_19 : Prop := ∃ k : ℝ, KOk P₀ c k ∧ ∃ L > 0, ∃ Df0 : ℝ, ∀ (S : State) (D : ℝ), SOk P₀ (c.kk k) S →
  SPrior_D A (c.kk k) S D → Df0 ≤ S.Df → Tori G14 (c.kk k) S D → P5At (c.kk k) Pal L S D

/-- what the rest of Part D uses of D.14, for the `c` with the `k₀` of D.14 -/
def D_14_use (Df0 : ℝ) : Prop := ∃ L > 0, ∀ (S : State) (D : ℝ), SOk P₀ c S → SPrior_D A c S D → Df0 ≤ S.Df →
  Tori G14 c S D → P5At c Pal L S D

/-- for the `k₀` that it provides it is the repaired statement `DR.D_14g` with the side condition `DR.WorkingOk` -/
theorem D_14_19.toDR {A G14 P₀ c Pal} (h : D_14_19 A G14 P₀ c Pal) :
    ∃ k, KOk P₀ c k ∧ ∃ Df0, DR.D_14g A P₀ (c.kk k) Pal (DR.WorkingOk (Tori G14 (c.kk k)) (c.kk k) Df0) := by
  obtain ⟨k, hk, L, hL, Df0, h⟩ := h
  exact ⟨k, hk, Df0, L, hL, fun S D hS hp hOk Q lam v J ext h1 h2 h3 h4 h5 h6 h7 =>
    h S D ⟨⟨hS, hOk.meas⟩, hOk.pres⟩ hp hOk.df hOk.g14 Q lam v J ext h1 h2 h3 h4 h5 h6 h7⟩

/-- `c_P` is a multiple `b₀·q` of the grain (it is "a fixed multiple of the periods of Φ and of b₀", line 3070) -/
def CPis (q : ℕ) : Prop := 0 < q ∧ c.cP = b₀ * q

/-! ## Operation A, D.8 for Operation A, D.8′ -/

/-- **Operation A, (D12)**, line 3352, as corrected: a face is standard, or inherited with standard ports of a
displaced grid; what the proof uses is `InhPorts`. New against `OpA'`: `C'` and `c_A` are chosen BEFORE `k₀` ("`C'` does not
depend on the mesh or on `k₀`"), `C''` and `O` after it. `w ≥ w₀`: the text states (D12) for every `w`, but uses it only for
`w → ∞`; for bounded `w` it would be a statement on the constant in `O_{𝖡,mesh}` only. -/
def OpA_19 : Prop := ∃ C' > 0, ∃ cA > 0, ∀ k : ℝ, KOk P₀ c k → ∀ Cm : ℝ, 0 ≤ Cm → ∃ C'' O w₀ : ℝ, 0 ≤ C'' ∧ 0 ≤ O ∧
  ∀ (S : State), MOk P₀ (c.kk k) S →
  ∀ (Q : Box) (lam : Record) (a L : ℝ) (ext : Ext), Near (c.kk k) Q → (S.P.B : ℝ) ≤ Q.s → w₀ ≤ Q.s → ext.ok Q lam →
    InhPorts S.P Cm a Q lam → 0 ≤ a → a ≤ cA → 1 ≤ L → DR.RatioBelowv (c.kk k) Pal S L Q.s →
    lower (S.P.p * Q.vol - errA S.P C' C'' O L a Q.s) (Zfree S 0 ext Q lam)

/-- **Lemma D.8 as Operation A uses it** (lines 3219, 3354): no raw tile of width `≥ r_*/2` is bad, so all terminals have
side `r_*`; "each costing `O_{r_*}(log s)` by Lemma D.3" (in the form for groups of actions, line 3134). The raw faces have
bounded elementary counts `KP ≤ C_m` and times at distance `s^{-C_m}` from the planes and, on one site, from each other.
The statement of D.8 says nothing about the data of a terminal, so this conclusion is not a consequence of that statement;
it is stated here with constants `C₁, C_ρ, c_H` before `k₀`. -/
def D_8A : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, ∀ k : ℝ, KOk P₀ c k → ∀ rs Cm : ℝ, 2 * (P₀.B : ℝ) ≤ rs → ∃ CB C : ℝ,
  ∀ (S : State), MOk P₀ (c.kk k) S →
  ∀ (W : Box) (lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha : ℝ) (ext : Ext),
    Near (c.kk k) W → rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    RawBox Pal S.P S.P.h₀ W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → rs / 2 ≤ T.width W → ¬ Bad S.P S.P.h₀ W lamW T) →
    (∀ T ∈ tilesAt (lastLevel S.P.B W.s), T.f ∈ I → (KP W lamW T : ℝ) ≤ Cm) →
    (∀ b ∈ lamW.acts, ∀ i ≤ 2 ^ lastLevel S.P.B W.s, W.s ^ (-Cm) ≤ |b.t - tplane W (lastLevel S.P.B W.s) i|) →
    (lamW.acts.Pairwise fun b b' => b.u.x = b'.u.x → W.s ^ (-Cm) ≤ |b.t - b'.t|) →
    ∃ R : RawDec, RawDecOk Pal S.P (c.kk k) S.P.h₀ rs C₁ Cρ W lamW I v Ha Ha Ha R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
        lower (-C * (1 + Real.log W.s)) (Zfree S 0 e (R.T i) (R.recT i t))

/-- the node of the recursion of D.8 that is the parent of the raw tile `T`: the dyadic sub-box of level `T.j - 1` at the
face `T.f` over the parent tile. -/
def nodeOf (W : Box) (T : Tile) : Box :=
  let j := T.j - 1
  match T.f with
  | .x1lo => subBox W j 0 (T.k1 / 2) (T.k2 / 2) | .x1hi => subBox W j (2 ^ j - 1) (T.k1 / 2) (T.k2 / 2)
  | .x2lo => subBox W j (T.k1 / 2) 0 (T.k2 / 2) | .x2hi => subBox W j (T.k1 / 2) (2 ^ j - 1) (T.k2 / 2)
  | .tlo => subBox W j (T.k1 / 2) (T.k2 / 2) 0 | .thi => subBox W j (T.k1 / 2) (T.k2 / 2) (2 ^ j - 1)

/-- correction: the times on standard faces of `W` that are incident to a terminal of side `> r_*` (the parent node of a
bad raw tile) are separated from the raw clock, the planes and each other ("may still be chosen"); all other times on
standard faces are at distance `L^{-Csep}` from the planes and, on one site, from each other (palette groups). -/
def SlotsOk (P : Params) (h Csep rs : ℝ) (Q : Box) (lam : Record) (W : Box) (lamW : Record) (I : Finset Face) : Prop :=
  (∀ a ∈ lamW.acts, a.f ∉ I → ∀ k ≤ 2 ^ lastLevel P.B W.s, Q.s ^ (-Csep) ≤ |a.t - tplane W (lastLevel P.B W.s) k|) ∧
  (lamW.acts.Pairwise fun a b => a.f ∉ I → b.f ∉ I → a.u.x = b.u.x → Q.s ^ (-Csep) ≤ |a.t - b.t|) ∧
  ∀ T ∈ allTiles P.B W, T.f ∈ I → Bad P h W lamW T → rs < 2 * T.width W →
    (∀ a ∈ lamW.acts, a.f ∉ I → a.u.x ∈ (nodeOf W T).sites → (nodeOf W T).t0 < a.t → a.t < (nodeOf W T).t1 →
      ∀ r ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - r|) ∧
    lamW.acts.Pairwise fun a b => a.f ∉ I → b.f ∉ I → a.u.x ∈ (nodeOf W T).sites → b.u.x ∈ (nodeOf W T).sites →
      (nodeOf W T).t0 < a.t → a.t < (nodeOf W T).t1 → (nodeOf W T).t0 < b.t → b.t < (nodeOf W T).t1 →
      Q.s ^ (-Csep) ≤ |a.t - b.t|

/-- fully separated standard times satisfy the condition -/
theorem SepStd.slotsOk {P : Params} {h Csep rs : ℝ} {Q W : Box} {lam lamW : Record} {I : Finset Face}
    (hs : SepStd P Csep Q lam W lamW I) : SlotsOk P h Csep rs Q lam W lamW I :=
  ⟨fun a ha hf => (hs.1 a ha hf).2, hs.2.imp fun h1 h2 h3 _ => h1 h2 h3,
    fun _ _ _ _ _ => ⟨fun a ha hf _ _ _ => (hs.1 a ha hf).1, hs.2.imp fun h1 h2 h3 _ _ _ _ _ _ => h1 h2 h3⟩⟩

open Classical in
/-- **Lemma D.8′, (A5)**, line 3241, as corrected: `SlotsOk` for the standard faces, tolerance `h ≤ 2h₀`,
allowance factor `mult ≤ 2`, added actions with (Q).  gives `H_a ≤ c`. The text's "no raw tile of side at least
`L^{ζ₀}` is bad" is used with `r ≤ 2L^{ζ₀}` for terminals. `c_H, C₁, C_ρ` are chosen before `k₀`. The raw tiles of `W` are
tiles of the root of nominal width equal (`RawFrom`); the nominal side of `W` is a dyadic fraction of `L` ("tiles of a given
dyadic grid", item 15, is obtained by taking for `Q` the virtual cell). -/
def D_8'_19 : Prop := ∃ cH > 0, ∃ C₁ Cρ : ℝ, 0 ≤ C₁ ∧ 0 ≤ Cρ ∧ ∀ k : ℝ, KOk P₀ c k → ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs →
  ∃ CB C L₀ : ℝ, ∀ (S : State), MOk P₀ (c.kk k) S → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face)
    (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near (c.kk k) W →
    rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SlotsOk S.P h Csep rs Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    ∃ R : RawDec, RawDecOk Pal S.P (c.kk k) h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

/-! ## D.16(ii) in full -/

/-- `e·X` for a field `e` that depends on the place: each ordinary move contributes its displacement at its first site and
its time, the centred occupation its time integral. A history of the free expansion with one-site prescribed actions: the
moves are the actions with two units. -/
def workLoc (P : Params) (Q : Box) (e : Site → ℝ → V3_D) (h : History) : ℝ :=
  (h.acts.map fun a => match a.us with
    | [u, u'] => ((u.a.n - u.a'.n : ℤ) : ℝ) * (if u'.x.1 = u.x.1 then e u.x a.t 1 else e u.x a.t 0)
    | _ => 0).sum +
  ∫ t in Q.t0..Q.t1, ∑ x ∈ Q.sites, (((wordAt h.w h.acts t x).n : ℝ) - P.ν) * e x t 2

/-- open supremum with a field that depends on the place -/
def openSupLoc (S : State) (str : ℝ) (Q : Box) (e : Site → ℝ → V3_D) : EReal :=
  ⨆ (lam : Record) (_ : Unrestricted str Q lam),
    logZ (Zcirc S.P 0 0 (fun h => PhiOn S.Φ Q .open_ h + workLoc S.P Q e h) Q lam)

/-- the pieces cut by `m` planes `n_i · y = s_i`: the sign pattern of a point -/
def signPat {m : ℕ} (pl : Fin m → V3_D × ℝ) (y : V3_D) : Fin m → Prop := fun i => dot3_D (pl i).1 y < (pl i).2
/-- a box in coordinates divided by `R` -/
def scaled (R : ℝ) (Q : Box) : Set V3_D := {y | (Q.x1 : ℝ) ≤ R * y 0 ∧ R * y 0 < Q.x1 + Q.L1 ∧ (Q.x2 : ℝ) ≤ R * y 1 ∧
  R * y 1 < Q.x2 + Q.L2 ∧ Q.t0 ≤ R * y 2 ∧ R * y 2 < Q.t1}

/-- **Lemma D.16(ii), second sentence**, line 3382: fields constant on the pieces of a fixed finite partition by planes;
`∑_pieces q(z_S)|S'|` is written as an integral. The planes are fixed in macroscopic coordinates `x/R`, the box ranges over a
compact family as in the first sentence and lies in `|y| ≤ 1/κ`. -/
def D_16_ii_pieces (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop := ∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ),
  Density R qj q → ∀ κ > 0, ∀ (m : ℕ) (pl : Fin m → V3_D × ℝ) (z : (Fin m → Prop) → V3_D), ∀ ε > 0, ∀ᶠ n in atTop,
  ∀ Q : Box, (∀ x ∈ [(Q.L1 : ℝ), (Q.L2 : ℝ), Q.len], κ * R.D n ≤ x ∧ x ≤ R.D n / κ) →
    (∀ y ∈ scaled (R.D n) Q, V3_D.sq y ≤ κ⁻¹ ^ 2) →
    openSupLoc (R.S n) c.str Q (fun x t => aR (R.S n).P (R.D n) •
        z (signPat pl ![(x.1 : ℝ) / R.D n, (x.2 : ℝ) / R.D n, t / R.D n])) ≤
      (((R.S n).P.p * Q.vol + TR (R.S n).P (R.D n) * (∫ y in scaled (R.D n) Q, q (z (signPat pl y))) +
        ε * TR (R.S n).P (R.D n) : ℝ) : EReal)

/-- Lemma D.16(ii): both sentences -/
def D_16_ii_19 (A : PriorPreds) (P₀ : Params) (c : DConst) (Ok : State → ℝ → Prop) : Prop := (∀ (R : Run A P₀ c), (∀ n, Ok (R.S n) (R.D n)) → ∀ (qj : ℕ → V3_D → ℝ) (q : V3_D → ℝ),
  Density R qj q → ∀ κ > 0, ∀ z : V3_D, ∀ ε > 0, ∀ᶠ n in atTop, ∀ Q : Box,
    (∀ x ∈ [(Q.L1 : ℝ), (Q.L2 : ℝ), Q.len], κ * R.D n ≤ x ∧ x ≤ R.D n / κ) →
    openSup (R.S n) c.str Q (aR (R.S n).P (R.D n) • z) ≤
      (((R.S n).P.p * Q.vol + aR (R.S n).P (R.D n) ^ 2 * Q.vol * q z + ε * TR (R.S n).P (R.D n) : ℝ) : EReal)) ∧
  D_16_ii_pieces A P₀ c Ok

#print axioms D_14_19.toDR
#print axioms SepStd.slotsOk
end FH
