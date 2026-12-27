/-
FH.PA_Pref: **the prefix as the output of the stages of Part C** (C.4 to C.6) applied to the definite family `F_0` on the definite path model `pm`: `prefA D b cst`. Nothing is free except the site basis `b` (a choice of the text, A.4) and
the constants `cst` of C.4 (functions of `D_f, Λ, r₀, ε₀` per list `F`). A function of `Φ^{[k]}` with refined support `S` is counted at `X = hull S` (all unrefined cells that touch `S`); the sum over the FIBRE of the hull is needed, because
two refined supports can have the same hull. Canonicity (C.11(d)) is used only to choose the torus: the least even side `≥ 200 R_k`. At rate zero a term that would read a pin is omitted (B.D5; Extension in C.8).
PROVED: `prefDef_unique`; `prefA_zero` (stage 0 has no potential); `prefA_periods` (even translations, exactly); `prefA_nopin`; `zero_iff`, `zero_fails` (the zero prefix fails as soon as one function of the stages is not zero).
NAMED: `InpD` (Input C.0, class of the model, exact trace), `Canon` (C.11(d)). No axioms, no `sorry`.
-/
import FH.PA_F0
import FH.P_All
import FH.R3_Out
open MeasureTheory FH.C FH.HI
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PA
open FHG

/-! ## chart of a support -/
open Classical in
/-- unrefined cells that touch a refined cell of `S` -/
def hul {d J : ℕ} [NeZero d] [NeZero J] (S : Finset (RC d J)) : Finset (Pl d × Fin J) :=
  Finset.univ.filter fun z => (z, none) ∈ S ∨ ∃ k : Fin 3, (z, some k) ∈ S ∨ ∃ z', nxt z' k = z ∧ (z', some k) ∈ S
def lo (X : Finset Cell) (f : Cell → ℤ) : ℤ := if h : X.Nonempty then X.inf' h f else 0
/-- even translation that brings `X` to a standard place inside the torus -/
def sA (d : ℕ) (X : Finset Cell) : Site := (2 * ((d : ℤ) / 8) - 2 * (lo X (fun z => z.1.1) / 2), 2 * ((d : ℤ) / 8) - 2 * (lo X (fun z => z.1.2) / 2))
def sT (J : ℕ) (X : Finset Cell) : ℤ := (J : ℤ) / 4 - lo X fun z => z.2
def inW (d : ℕ) (x : Site) : Prop := 0 ≤ x.1 ∧ x.1 < d ∧ 0 ≤ x.2 ∧ x.2 < d
def fits (d J : ℕ) (X : Finset Cell) : Prop := X.Nonempty ∧ ∀ z ∈ shiftCells (sA d X) (sT J X) X, inW d z.1 ∧ 0 ≤ z.2 ∧ z.2 < J
section
variable (d J : ℕ) [NeZero d] [NeZero J]
def img (X : Finset Cell) : Finset (Pl d × Fin J) := (shiftCells (sA d X) (sT J X) X).image fun z => (tp d z.1, tj J z.2)
open Classical in
/-- the torus history that a history shows in the window -/
def rdH (h : History) : Hs d := srt (fun p => wordAt h.w h.acts 0 ((p.1 : ℕ), (p.2 : ℕ)))
  ((h.acts.filter fun a => 0 < a.t ∧ a.t < (J:ℝ)).map fun a => (a.t, Sum.inr ((a.us.filter fun u => inW d u.x).map fun u => (tp d u.x, u.a, u.a'), none, a.pin)))
open Classical in
def rdM (mk : FHG.Marks) : Finset (Mrk d) := ((mk.filter fun p => inW d p.1 ∧ 0 < p.2 ∧ p.2 < (J:ℝ)).map fun p => Mrk.ps (tp d p.1, p.2)).toFinset
end

/-! ## the prefix -/
/-- a pin acts in `X` -/
def pinIn (X : Finset Cell) (h : History) : Prop := ∃ a ∈ h.acts, a.pin = true ∧ ∃ u ∈ a.us, ∃ z ∈ X, z.1 = u.x ∧ a.t ∈ cellTime z.2
/-- constants of C.4 for a list `F` -/
abbrev CstF := Fix3 → ℝ → ℝ → ℝ → ℝ → FH.C.Cst
/-- the parameters of the kernels: `prm` does not depend on the prefix -/
def Pm' (D : Local) (F : Fix3) (q : Par) (μ m : ℝ) : Params := prm (FH.P.modelP0 D) F q μ m
theorem Pm'_eq (D : Local) (pref) (F : Fix3) (q : Par) (μ m : ℝ) : prm (FH.P.modelP D pref) F q μ m = Pm' D F q μ m := rfl
section
variable (D : Local) (b : SBas D) (cst : CstF) (F : Fix3) (q : Par) (μ m : ℝ)
def cq : FH.C.Cst := cst F q.Df q.Λ q.r₀ q.ε₀
/-- `(Φ^{[k]}, 𝓕_k)` on the torus `d × d × J` -/
def stg (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (g : ℝ) (k : ℕ) : Pot (pm (Pm' D F q μ m) hor d J) × Fam (pm (Pm' D F q μ m) hor d J) g :=
  stage (cq cst F q) q.R₀ (F0 b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g) k
open Classical in
/-- `Φ^{[k],y,g}_X` computed on the torus `d × d × J` -/
def prefT (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) (y : FHG.Fld) (g : ℝ) : MPot := fun X h mk =>
  if g = 0 ∧ pinIn X h then 0 else if fits d J X then
    let h' := h.shift (sA d X) (sT J X); let mk' := mk.map fun p => ((p.1.1 + (sA d X).1, p.1.2 + (sA d X).2), p.2 + ((sT J X : ℤ) : ℝ))
    ∑' a : (stg D b cst F q μ m d J y.hor g k).1.ι, if hul (d := d) (J := J) ((stg D b cst F q μ m d J y.hor g k).1.sup a) = img d J X then
      ((stg D b cst F q μ m d J y.hor g k).1.val a (rdH d J h') (rdM d J mk') (FH.W.cx y)).re else 0
  else 0
/-- least even side `≥ 200 r` (and `≥ 8`) -/
def sid (r : ℝ) : ℕ := 2 * (⌈100 * r⌉₊ + 4)
instance (r) : NeZero (sid r) := ⟨by unfold sid; omega⟩
theorem sid_ge (r : ℝ) : 200 * r ≤ sid r ∧ Even (sid r) := by
  refine ⟨?_, even_two_mul _⟩
  have := Nat.le_ceil (100 * r); unfold sid; push_cast; linarith
end
/-- **the prefix**: output of the stages `j < k` of Part C applied to `F_0` -/
def prefA (D : Local) (b : SBas D) (cst : CstF) : Fix3 → Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → MPot := fun F q μ m k y g => prefT D b cst F q μ m (sid (Rj F q k)) (sid (Rj F q k)) k y g
/-- the condition that determines the prefix -/
def PrefDef (D : Local) (b : SBas D) (cst : CstF) (pref : Fix3 → Par → ℝ → ℝ → ℕ → FHG.Fld → ℝ → MPot) : Prop :=
  ∀ F q μ m k y g X h mk, pref F q μ m k y g X h mk = prefA D b cst F q μ m k y g X h mk
theorem prefDef_unique (D : Local) (b : SBas D) (cst : CstF) : ∃! pref, PrefDef D b cst pref :=
  ⟨prefA D b cst, fun _ _ _ _ _ _ _ _ _ _ => rfl, fun p h => by funext F q μ m k y g X H mk; exact h F q μ m k y g X H mk⟩

/-! ## facts -/
section
variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}
/-- stage 0: no potential -/
theorem prefA_zero (y g X h mk) : prefA D b cst F q μ m 0 y g X h mk = 0 := by
  unfold prefA prefT
  split_ifs
  · rfl
  · haveI : IsEmpty (stg D b cst F q μ m (sid (Rj F q 0)) (sid (Rj F q 0)) y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty
  · rfl
/-- clause `nopin` of `Shape`, asked at rate 0 -/
theorem prefA_nopin (k y X h mk) (hp : pinIn X h) : prefA D b cst F q μ m k y 0 X h mk = 0 := by
  unfold prefA prefT; rw [if_pos ⟨rfl, hp⟩]
lemma lo_shift (a : Site) (j : ℤ) (X : Finset Cell) (hX : X.Nonempty) (f : Cell → ℤ) (c : ℤ) (hf : ∀ z : Cell, f ((z.1.1 + a.1, z.1.2 + a.2), z.2 + j) = f z + c) : lo (shiftCells a j X) f = lo X f + c := by
  have h2 : (shiftCells a j X).Nonempty := hX.image _
  unfold lo; rw [dif_pos hX, dif_pos h2]
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, e⟩ := X.exists_mem_eq_inf' hX f
    rw [e, ← hf]; exact Finset.inf'_le _ (Finset.mem_image_of_mem _ hz)
  · refine (Finset.le_inf'_iff _ _).2 fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    rw [hf]; exact add_le_add_right (Finset.inf'_le _ hw) c
lemma sA_shift {d : ℕ} {a : Site} (h1 : Even a.1) (h2 : Even a.2) (j : ℤ) {X : Finset Cell} (hX : X.Nonempty) : sA d (shiftCells a j X) = ((sA d X).1 - a.1, (sA d X).2 - a.2) := by
  unfold sA
  rw [lo_shift a j X hX _ a.1 fun z => rfl, lo_shift a j X hX _ a.2 fun z => rfl]
  obtain ⟨u, hu⟩ := h1; obtain ⟨v, hv⟩ := h2
  ext <;> simp only [] <;> omega
lemma sT_shift {J : ℕ} (a : Site) (j : ℤ) {X : Finset Cell} (hX : X.Nonempty) : sT J (shiftCells a j X) = sT J X - j := by
  unfold sT; rw [lo_shift a j X hX _ j fun z => rfl]; ring
lemma sc_comp (a a' : Site) (j j' : ℤ) (X : Finset Cell) : shiftCells (a'.1 - a.1, a'.2 - a.2) (j' - j) (shiftCells a j X) = shiftCells a' j' X := by
  unfold shiftCells; rw [Finset.image_image]; refine Finset.image_congr fun z _ => ?_
  simp only [Function.comp, Prod.mk.injEq]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
lemma hs_comp (a a' : Site) (j j' : ℤ) (h : History) : (h.shift a j).shift (a'.1 - a.1, a'.2 - a.2) (j' - j) = h.shift a' j' := by
  unfold History.shift; simp only [List.map_map]
  congr 1
  · funext x; congr 1; ext <;> simp <;> ring
  · refine List.map_congr_left fun t _ => ?_
    simp only [Function.comp, List.map_map, Timed.mk.injEq, and_true]
    refine ⟨by push_cast; ring, List.map_congr_left fun u _ => ?_⟩
    simp only [Function.comp, Unit1.shift, Unit1.mk.injEq, Prod.mk.injEq, and_true]; constructor <;> ring
open Classical in
/-- **even translations** (clause `periods` of `Shape`), at every rate, stage and field -/
theorem prefA_periods (k y g) (a : Site) (j : ℤ) (X h mk) (h1 : Even a.1) (h2 : Even a.2) :
    prefA D b cst F q μ m k y g (shiftCells a j X) (h.shift a j) (mk.map fun p => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + j)) = prefA D b cst F q μ m k y g X h mk := by
  unfold prefA prefT
  have p : pinIn (shiftCells a j X) (h.shift a j) ↔ pinIn X h := by
    unfold pinIn History.shift shiftCells
    simp only [List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, hp, u, hu, _, ⟨z, hz, rfl⟩, e, c⟩
      obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hu
      refine ⟨t, ht, hp, u', hu', z, hz, ?_, ?_⟩
      · simp only [Unit1.shift, Prod.mk.injEq] at e; exact Prod.ext (by linarith [e.1]) (by linarith [e.2])
      · simp only [cellTime, Set.mem_Ico] at c ⊢; push_cast at c; constructor <;> linarith [c.1, c.2]
    · rintro ⟨t, ht, hp, u, hu, z, hz, e, c⟩
      refine ⟨_, ⟨t, ht, rfl⟩, hp, _, List.mem_map_of_mem hu, _, ⟨z, hz, rfl⟩, by rw [e]; rfl, ?_⟩
      simp only [cellTime, Set.mem_Ico] at c ⊢; push_cast; constructor <;> linarith [c.1, c.2]
  rw [p]
  by_cases hX : X.Nonempty
  · have f : fits (sid (Rj F q k)) (sid (Rj F q k)) (shiftCells a j X) ↔ fits (sid (Rj F q k)) (sid (Rj F q k)) X := by
      unfold fits; rw [sA_shift h1 h2 j hX, sT_shift a j hX, sc_comp]; simp only [hX, hX.image, shiftCells]
    have i : img (sid (Rj F q k)) (sid (Rj F q k)) (shiftCells a j X) = img (sid (Rj F q k)) (sid (Rj F q k)) X := by
      unfold img; rw [sA_shift h1 h2 j hX, sT_shift a j hX, sc_comp]
    have mm : ((mk.map fun p : Site × ℝ => ((p.1.1 + a.1, p.1.2 + a.2), p.2 + (j:ℝ))).map fun p => ((p.1.1 + (sA (sid (Rj F q k)) (shiftCells a j X)).1, p.1.2 + (sA (sid (Rj F q k)) (shiftCells a j X)).2), p.2 + ((sT (sid (Rj F q k)) (shiftCells a j X) : ℤ) : ℝ))) =
        mk.map fun p => ((p.1.1 + (sA (sid (Rj F q k)) X).1, p.1.2 + (sA (sid (Rj F q k)) X).2), p.2 + ((sT (sid (Rj F q k)) X : ℤ) : ℝ)) := by
      rw [List.map_map, sA_shift h1 h2 j hX, sT_shift a j hX]; refine List.map_congr_left fun p _ => ?_
      simp only [Function.comp, Prod.mk.injEq]; push_cast; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> ring
    have hh : (h.shift a j).shift (sA (sid (Rj F q k)) (shiftCells a j X)) (sT (sid (Rj F q k)) (shiftCells a j X)) = h.shift (sA (sid (Rj F q k)) X) (sT (sid (Rj F q k)) X) := by
      rw [sA_shift h1 h2 j hX, sT_shift a j hX, hs_comp]
    simp only [i, mm, hh]
    exact if_congr Iff.rfl rfl (if_congr f rfl rfl)
  · have n1 : ¬ fits (sid (Rj F q k)) (sid (Rj F q k)) X := fun h => hX h.1
    have n2 : ¬ fits (sid (Rj F q k)) (sid (Rj F q k)) (shiftCells a j X) := fun h => hX (Finset.image_nonempty.1 h.1)
    rw [if_neg n1, if_neg n2]

/-! ### the zero prefix -/
theorem zero_iff : PrefDef D b cst (fun _ _ _ _ _ _ _ _ _ _ => 0) ↔ ∀ F q μ m k y g X h mk, prefA D b cst F q μ m k y g X h mk = 0 :=
  ⟨fun h F q μ m k y g X H mk => (h F q μ m k y g X H mk).symm, fun h F q μ m k y g X H mk => (h F q μ m k y g X H mk).symm⟩
/-- eligible labels of the first stage are the footprints of one cell -/
theorem elig0 {ε κ g : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J] (Z : (F0 b ε P hor d J κ g).ι) : Elig (2 ^ 0) ((F0 b ε P hor d J κ g).lab Z) ↔ Z.1.card = 1 := by
  have : 0 < Z.1.card := Finset.card_pos.2 Z.2.1
  show Z.1.card < 2 * 2 ^ 0 ↔ _
  omega
/-- **the zero prefix does not satisfy `PrefDef`** as soon as ONE ratio `G_A` (C9) of a one-cell primitive `A ∈ F_0` is not zero on a history of the chart of its support, `A` being the only primitive with that support -/
theorem zero_fails (F : Fix3) (q : Par) (μ m : ℝ) (y : FHG.Fld) (g : ℝ) (X : Finset Cell) (h : History) (mk : FHG.Marks)
    (hf : fits (sid (Rj F q 1)) (sid (Rj F q 1)) X) (hp : ¬ (g = 0 ∧ pinIn X h))
    (Z : (F0 b q.ε (Pm' D F q μ m) y.hor (sid (Rj F q 1)) (sid (Rj F q 1)) (cq cst F q).κ g).ι) (hZ : Z.1.card = 1)
    (hs : ∀ Z' : (F0 b q.ε (Pm' D F q μ m) y.hor (sid (Rj F q 1)) (sid (Rj F q 1)) (cq cst F q).κ g).ι, Z'.1.card = 1 →
      (hul (d := sid (Rj F q 1)) (J := sid (Rj F q 1)) ((pm (Pm' D F q μ m) y.hor (sid (Rj F q 1)) (sid (Rj F q 1))).B ((F0 b q.ε (Pm' D F q μ m) y.hor (sid (Rj F q 1)) (sid (Rj F q 1)) (cq cst F q).κ g).lab Z').anchor (4 * (cq cst F q).Rj q.R₀ 0)) =
        img (sid (Rj F q 1)) (sid (Rj F q 1)) X ↔ Z' = Z))
    (hG : (GA (Pot.zero _) ((F0 b q.ε (Pm' D F q μ m) y.hor (sid (Rj F q 1)) (sid (Rj F q 1)) (cq cst F q).κ g).lab Z) ((cq cst F q).Rj q.R₀ 0) (FH.W.cx y)
      (rdH (sid (Rj F q 1)) (sid (Rj F q 1)) (h.shift (sA (sid (Rj F q 1)) X) (sT (sid (Rj F q 1)) X)))
      (rdM (sid (Rj F q 1)) (sid (Rj F q 1)) (mk.map fun p => ((p.1.1 + (sA (sid (Rj F q 1)) X).1, p.1.2 + (sA (sid (Rj F q 1)) X).2), p.2 + ((sT (sid (Rj F q 1)) X : ℤ) : ℝ))))).re ≠ 0) :
    ¬ PrefDef D b cst fun _ _ _ _ _ _ _ _ _ _ => 0 := by
  rw [zero_iff]; push_neg
  refine ⟨F, q, μ, m, 1, y, g, X, h, mk, ?_⟩
  unfold prefA prefT
  rw [if_neg hp, if_pos hf]
  let a : (stg D b cst F q μ m (sid (Rj F q 1)) (sid (Rj F q 1)) y.hor g 1).1.ι := Sum.inr ⟨Z, (elig0 Z).2 hZ⟩
  intro h0
  apply hG
  dsimp only at h0
  rw [tsum_eq_single a ?_] at h0
  · exact (if_pos ((hs Z hZ).2 rfl)).symm.trans h0
  · rintro (e | ⟨Z', hZ'⟩) ne
    · exact e.elim
    · refine if_neg fun e => ne ?_
      have : Z' = Z := (hs Z' ((elig0 Z').1 hZ')).1 e
      subst this; rfl
end

/-! ## what remains, as named statements -/
/-- **Input C.0 for `F_0`, the class of the model, and the exact trace.** (i) `Mod`, `CutR`: C.1, C.2 and the elementary geometry for the DEFINITE `pm`; (ii) `Input0`: A.7 to A.10 and B.2 (the clause `rep` is empty here because `Zex` is the
sum (C5) itself); (iii) the sum (C5) at `U = 0` is `ZexP D`: A.4, A.5 (`A16_tilt`), Dyson expansion, A.6, A.7 and A.10(1). Constants as in `PrefOut` -/
def InpD [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) (C₅ Cr : Fix3 → ℝ) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S → InI (FH.P.modelP0 D) F q S μ →
  Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * Rj F q i ≤ d → 200 * Rj F q i ≤ J →
    let P := Pm' D F q μ m; let c := cq cst F q; let F₀ := F0 b q.ε P hor d J c.κ g
    Mod (pm P hor d J) g (agT d J) c (C₅ F) q.R₀ ∧ FH.BR.CutR (pm P hor d J) g ∧
    Input0 (agT d J) c (c.lam q.R₀ 0) (Cr F) (fun L => (pm P hor d J).per / 3 ≤ (pm P hor d J).diam L.S) (Zrep (Pot.zero _) F₀) F₀ ∧
    ∀ y : FHG.Fld, y.hor = hor → ‖FH.W.cx y‖ ≤ c.ys → Zrep (Pot.zero _) F₀ (FH.W.cx y) = ((FH.P.ZexP D q.ε μ (2 * m) d J y g : ℝ) : ℂ)
/-- **C.11(d)**: the functions do not depend on the torus -/
def Canon [FHGR.U.Item3] (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ), 0 ≤ g → g ≤ 1 →
  ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k → ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J → 200 * Rj F q k ≤ d → 200 * Rj F q k ≤ J → prefT D b cst F q μ m d J k y g = prefA D b cst F q μ m k y g
end FH.PA
#print axioms FH.PA.prefDef_unique
#print axioms FH.PA.prefA_zero
#print axioms FH.PA.prefA_periods
#print axioms FH.PA.zero_fails
