/-
FH.CN_Can: **C.11(d), `CanB6` (FH.R6_OutB), reduced to the statement `ChT` about one chart** (`canB6_of`): between two tori with periods `≥ 200 R_{k+1}` there is, about every support of diameter `≤ 9R_k`, a local isomorphism of the path models `pmC` (FH.CN_Iso) under which the primitive labels correspond.
`ChT` is NAMED and not proved. It speaks only of the geometry, of trial lists, of kernels and admission in ONE cube and of the primitive labels `F0B`; not of stages, of (LC), of C.10. PROVED here: supports of diameter `> 9R_k` give 0 on both tori (`wid`), small supports fit (`fits_small`), the sums over the fibres
agree. Deviation from the text (Theorem C.11(d)): none in the statement. No axioms, no `sorry`.
-/
import FH.R6_OutB
import FH.CN_IsoS
import FH.SY_Conn
open MeasureTheory
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.CN
open FH.R6
open FH.C FH.HI FH.PA
open FH.SY (z0 hul_near)
open FH.PB hiding AB AB_fin all_le fib_sum mem_shift mkS mrX mrX_shift NB new_sum old_sum pin_agr prefB prefB_empty prefB_nopin prefB_periods prefB_reads prefB_shape prefB_zero prefS_of prefTB stB SymT valB valB_diff VB
open FHG hiding Fld C17
section geo
variable {d J : ℕ} [NeZero d] [NeZero J]
lemma crd {X : Finset Cell} {z z' : Cell} (h : z ∈ X) (h' : z' ∈ X) : |z.1.1 - z'.1.1| ≤ FH.cdiam X ∧ |z.1.2 - z'.1.2| ≤ FH.cdiam X ∧ |z.2 - z'.2| ≤ FH.cdiam X := by
  have : FH.cdist z z' ≤ FH.cdiam X := (Finset.le_sup (f := fun w => FH.cdist z w) h').trans (Finset.le_sup (f := fun w => X.sup fun w' => FH.cdist w w') h)
  unfold FH.cdist at this
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> omega
lemma lo_at {X : Finset Cell} (h : X.Nonempty) (f : Cell → ℤ) : (∃ z ∈ X, PA.lo X f = f z) ∧ ∀ z ∈ X, PA.lo X f ≤ f z := by
  unfold PA.lo; rw [dif_pos h]
  exact ⟨Finset.exists_mem_eq_inf' h f, fun z hz => Finset.inf'_le f hz⟩
/-- small supports fit into the torus -/
theorem fits_small {X : Finset Cell} (h : X.Nonempty) (h1 : 4 * FH.cdiam X + 16 ≤ d) (h2 : 4 * FH.cdiam X + 16 ≤ J) : fits d J X := by
  refine ⟨h, fun w hw => ?_⟩
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
  obtain ⟨⟨a, ha, e1⟩, l1⟩ := lo_at h fun z => z.1.1
  obtain ⟨⟨b, hb, e2⟩, l2⟩ := lo_at h fun z => z.1.2
  obtain ⟨⟨c, hc, e3⟩, l3⟩ := lo_at h fun z => z.2
  have a1 := (crd hz ha).1; have b1 := (crd hz hb).2.1; have c1 := (crd hz hc).2.2
  have l1 := l1 z hz; have l2 := l2 z hz; have l3 := l3 z hz
  unfold inW sA sT; dsimp only at *
  rw [abs_le] at a1 b1 c1
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> dsimp only <;> omega
lemma cdf_small {p : ℕ} {x B : ℝ} (hp : 0 < p) (h : |cdf p x| ≤ B) (hx : |x| < p - B) : |x| ≤ B := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  unfold cdf at h
  by_cases r : round (x / p) = 0
  · rwa [r, Int.cast_zero, mul_zero, sub_zero] at h
  · exfalso
    have r1 : (1:ℝ) ≤ |((round (x / p) : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs r
    have : (p:ℝ) ≤ |p * ((round (x / p) : ℤ) : ℝ)| := by rw [abs_mul, abs_of_pos hp']; nlinarith
    have := abs_sub_abs_le_abs_sub (p * ((round (x / p) : ℤ) : ℝ)) x
    rw [abs_sub_comm] at this; linarith
/-- a support whose image is the hull of a ball of radius `ρ` has diameter `≤ 2ρ + 2` -/
theorem wid {X : Finset Cell} (hf : fits d J X) {b : ℝ × ℝ × ℝ} {ρ : ℝ} (h : hul (Bl (d := d) (J := J) b ρ) = img d J X) (h1 : 8 * ρ + 24 ≤ d) (h2 : 8 * ρ + 24 ≤ J) (r0 : 0 ≤ ρ) : (FH.cdiam X : ℝ) ≤ 2 * ρ + 2 := by
  have key : ∀ z ∈ X, ∀ z' ∈ X, (FH.cdist z z' : ℝ) ≤ 2 * ρ + 2 := by
    intro z hz z' hz'
    have N : ∀ z ∈ X, dP d J (pos (z0 (prj (d := d) (J := J) ((z.1.1 + (sA d X).1, z.1.2 + (sA d X).2), z.2 + sT J X)))) b ≤ ρ + 1 := fun z hz => by
      have m : prj (d := d) (J := J) ((z.1.1 + (sA d X).1, z.1.2 + (sA d X).2), z.2 + sT J X) ∈ hul (Bl (d := d) (J := J) b ρ) := by
        rw [h]; exact Finset.mem_image_of_mem prj (Finset.mem_image_of_mem _ hz)
      obtain ⟨c, hc, e⟩ := hul_near m
      have := (Finset.mem_filter.1 hc).2
      exact (dP_tri _ _ _).trans (by linarith)
    have D := (dP_tri _ b _).trans (add_le_add (N z hz) ((dP_symm b _).le.trans (N z' hz')))
    obtain ⟨⟨a1, a2, a3, a4⟩, a5, a6⟩ := hf.2 _ (Finset.mem_image_of_mem _ hz)
    obtain ⟨⟨b1, b2, b3, b4⟩, b5, b6⟩ := hf.2 _ (Finset.mem_image_of_mem _ hz')
    have L := (lo_at hf.1 fun z => z.1.1).2; have L' := (lo_at hf.1 fun z => z.1.2).2; have L'' := (lo_at hf.1 fun z => z.2).2
    have l1 := L z hz; have l2 := L z' hz'; have l3 := L' z hz; have l4 := L' z' hz'; have l5 := L'' z hz; have l6 := L'' z' hz'
    dsimp only at a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 l1 l2 l3 l4 l5 l6
    have T : ∀ (n : ℕ) [NeZero n] (u : ℤ), 0 ≤ u → u < n → (((u % n).toNat : ℕ) : ℝ) = (u : ℝ) := fun n _ u h h' => by
      rw [Int.emod_eq_of_lt h h']; exact_mod_cast congrArg (fun i : ℤ => (i : ℝ)) (Int.toNat_of_nonneg h)
    have C : ∀ (n : ℕ) [NeZero n] (u v s : ℤ), 0 ≤ u + s → u + s < n → 0 ≤ v + s → v + s < n → (n:ℤ) / 4 - 2 ≤ u + s → (n:ℤ) / 4 - 2 ≤ v + s → 8 * ρ + 24 ≤ n → |cdf n (((u + s : ℤ) : ℝ) - ((v + s : ℤ) : ℝ))| ≤ 2 * ρ + 2 → |((u - v : ℤ) : ℝ)| ≤ 2 * ρ + 2 := by
      intro n _ u v s h1 h2 h3 h4 h5 h6 h7 h8
      have e : ((u + s : ℤ) : ℝ) - ((v + s : ℤ) : ℝ) = ((u - v : ℤ) : ℝ) := by push_cast; ring
      rw [e] at h8
      refine cdf_small (NeZero.pos n) h8 ?_
      have : 4 * |u - v| ≤ 3 * n + 12 := by rcases abs_cases (u - v) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> omega
      have : 4 * |((u - v : ℤ) : ℝ)| ≤ 3 * n + 12 := by exact_mod_cast this
      linarith
    have D1 : |cdf d (((tp d (z.1.1 + (sA d X).1, z.1.2 + (sA d X).2)).1 : ℕ) + (if (none : Option (Fin 3)) = some 0 then 1/2 else 0) - (((tp d (z'.1.1 + (sA d X).1, z'.1.2 + (sA d X).2)).1 : ℕ) + (if (none : Option (Fin 3)) = some 0 then 1/2 else 0)))| ≤ 2 * ρ + 2 := (le_max_left _ _).trans (D.trans (by linarith))
    have D2 : |cdf d (((tp d (z.1.1 + (sA d X).1, z.1.2 + (sA d X).2)).2 : ℕ) + (if (none : Option (Fin 3)) = some 1 then 1/2 else 0) - (((tp d (z'.1.1 + (sA d X).1, z'.1.2 + (sA d X).2)).2 : ℕ) + (if (none : Option (Fin 3)) = some 1 then 1/2 else 0)))| ≤ 2 * ρ + 2 := ((le_max_left _ _).trans (le_max_right _ _)).trans (D.trans (by linarith))
    have D3 : |cdf J (((tj J (z.2 + sT J X)) : ℕ) + 1/2 + (if (none : Option (Fin 3)) = some 2 then 1/2 else 0) - (((tj J (z'.2 + sT J X)) : ℕ) + 1/2 + (if (none : Option (Fin 3)) = some 2 then 1/2 else 0)))| ≤ 2 * ρ + 2 := ((le_max_right _ _).trans (le_max_right _ _)).trans (D.trans (by linarith))
    simp only [reduceCtorEq, if_false, add_zero, add_sub_add_right_eq_sub, tp, PA.tj] at D1 D2 D3
    rw [T d _ a1 a2, T d _ b1 b2] at D1
    rw [T d _ a3 a4, T d _ b3 b4] at D2
    rw [T J _ a5 a6, T J _ b5 b6] at D3
    have E1 := C d _ _ _ a1 a2 b1 b2 (by unfold sA; dsimp only; omega) (by unfold sA; dsimp only; omega) h1 D1
    have E2 := C d _ _ _ a3 a4 b3 b4 (by unfold sA; dsimp only; omega) (by unfold sA; dsimp only; omega) h1 D2
    have E3 := C J _ _ _ a5 a6 b5 b6 (by unfold sT; omega) (by unfold sT; omega) h2 D3
    have na : ∀ u : ℤ, ((u.natAbs : ℕ) : ℝ) = |(u : ℝ)| := fun u => by rw [Nat.cast_natAbs, Int.cast_abs]
    unfold FH.cdist; push_cast [Nat.cast_max]
    exact max_le (max_le (by rw [na]; exact E1) (by rw [na]; exact E2)) (by rw [na]; exact E3)
  have : FH.cdiam X ≤ ⌊2 * ρ + 2⌋₊ := Finset.sup_le fun z hz => Finset.sup_le fun z' hz' => Nat.le_floor (key z hz z' hz')
  exact (Nat.cast_le.2 this).trans (Nat.floor_le (by linarith))
end geo
/-! ## the named statement -/
section main
variable [FHGR.U.Item3]
open FHGR.U (Adm3)
/-- shifted support, history, markers: what the definition of `prefTB` reads -/
abbrev Sc (d J : ℕ) (X : Finset Cell) : Finset Cell := FH.shiftCells (sA d X) (sT J X) X
/-- **a chart between two tori about `X`**: a local isomorphism (FH.CN_Iso) for radii in `[ρ₀,ρ]` with corresponding primitive labels; its window holds the refined supports with hull `X`; torus histories that show `h` in `X` correspond, and exist on both tori or on none -/
def Chart {P : Params} {hor : Bool} {g : ℝ} (ρ₀ ρ : ℝ) (d J d' J' : ℕ) [NeZero d] [NeZero J] [NeZero d'] [NeZero J'] (F₀ : Fam (pmC d J P hor) g) (F₀' : Fam (pmC d' J' P hor) g) (X : Finset Cell) : Prop :=
  ∃ (I : LocI (pmC d J P hor) (pmC d' J' P hor) g ρ₀ ρ) (r : F₀.ι → F₀'.ι → Prop), FR I F₀ F₀' r ∧
    (∀ S : Finset (RC d J), hul S = img d J X → S ⊆ I.W) ∧ (∀ S' : Finset (RC d' J'), hul S' = img d' J' X → S' ⊆ I.W') ∧
    (∀ S : Finset (RC d J), S ⊆ I.W → (hul S = img d J X ↔ hul (d := d') (J := J') (S.image I.φ) = img d' J' X)) ∧
    ∀ (h : History) (mk : FHG.Marks), ((∃ ω : HB d J, Shw (Sc d J X) (h.shift (sA d X) (sT J X)) ω) ↔ ∃ ω' : HB d' J', Shw (Sc d' J' X) (h.shift (sA d' X) (sT J' X)) ω') ∧
      ∀ (ω : HB d J) (ω' : HB d' J'), Shw (Sc d J X) (h.shift (sA d X) (sT J X)) ω → Shw (Sc d' J' X) (h.shift (sA d' X) (sT J' X)) ω' → ∀ S : Finset (RC d J), hul S = img d J X →
        I.HR S (ω, mrX d J (Sc d J X) (mkS (sA d X) (sT J X) mk)) (ω', mrX d' J' (Sc d' J' X) (mkS (sA d' X) (sT J' X) mk))
/-- NAMED: charts exist about every support of diameter `≤ 9R_k`, on even tori with periods `≥ 200R_{k+1}` -/
def ChT (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → ∀ (μ m g : ℝ) (k : ℕ), 0 ≤ g → g ≤ 1 → ∀ (d J d' J' : ℕ) [NeZero d] [NeZero J] [NeZero d'] [NeZero J'] (hor : Bool),
  Even d → Even J → Even d' → Even J' → 200 * FHG.Rj F q (k + 1) ≤ d → 200 * FHG.Rj F q (k + 1) ≤ J → 200 * FHG.Rj F q (k + 1) ≤ d' → 200 * FHG.Rj F q (k + 1) ≤ J' → ∀ X : Finset Cell, X.Nonempty → (FH.cdiam X : ℝ) ≤ 9 * FHG.Rj F q k →
    Chart q.R₀ (FHG.Rj F q k) d J d' J' (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) (famC (F0B b q.ε (Pm' D F q μ m) hor d' J' (cq cst F q).κ g)) X
/-! ## the reduction -/
omit [FHGR.U.Item3] in
lemma fam0 {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (e0 : 0 < ε) (P : Params) (hor : Bool) {d J : ℕ} [NeZero d] [NeZero J] (ed : Even d) (h4 : 4 ≤ d) (c : Cst) (hκ : 0 ≤ c.κ) (g : ℝ) {R₀ : ℝ} (hR : 2800 ≤ R₀) (a : (famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).ι) :
    ((famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a).S.Nonempty ∧ C10 c R₀ 0 ((famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a) := by
  have ok := ok5C (d := d) (J := J) hD b e0 P hor ed h4 hκ (le_refl (1 / 8 : ℝ)) g a
  have hs : (((famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a).S.card : ℝ) + (pmC d J P hor).diam ((famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a).S ≤ 14 * ((famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a).m := szr_size P hor a.2.1 a.2.2.1
  refine ⟨ok.conn.1, ?_⟩
  set L := (famC (P := P) (hor := hor) (F0B b ε P hor d J c.κ g)).lab a
  haveI : IsEmpty L.nF := inferInstanceAs (IsEmpty Empty)
  have m1 : (1 : ℝ) ≤ L.m := by exact_mod_cast ok.m1
  have d0 : 0 ≤ (pmC d J P hor).diam L.S := FH.BR.diam_nonneg L.S
  have c0 : (0 : ℝ) ≤ L.S.card := Nat.cast_nonneg _
  have e0 : c.Rj R₀ 0 = R₀ := by simp [Cst.Rj]
  unfold C10; rw [e0]
  have hCr : 14 * (L.m : ℝ) ≤ 1 / 200 * R₀ * L.m := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hR3 : R₀ ≤ R₀ ^ 3 := by nlinarith [mul_self_nonneg (R₀ - 1)]
  refine ⟨ok.m1, ?_, ?_, ?_, fun i => isEmptyElim i⟩
  · rw [pow_zero, div_one]; linarith
  · rw [pow_zero, div_one]; nlinarith
  · have : L.fsum = 0 := by unfold Label.fsum; exact Finset.sum_of_isEmpty _
    rw [this]; have := Real.rpow_nonneg (by linarith : 0 ≤ R₀) (3 / 2 : ℝ); positivity
/-- **`CanB6` from charts** -/
theorem canB6_of {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {t1 t2 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h2 : ChT D b cst t2) : ∃ t : Fix3 → Thr, CanB6 D b cst t := by
  classical
  obtain ⟨Cv, hv, h1⟩ := h1
  let R : Cst → ℝ := fun c => if h : c.Ok ∧ 256 ≤ c.Cv then (sinvC c h.1 h.2).choose else 0
  refine ⟨fun F => ((t1 F).sup (t2 F)).sup ⟨0, fun a b' r e => max 2800 (R (cst F a b' r e)), 1, one_pos⟩, fun F hF hτ q hq μ m k y g g0 g1 hy d J _ _ ed eJ hd hJ => ?_⟩
  obtain ⟨C4, -, h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok, cv, -⟩, e1, -⟩, -⟩ := h1 q hq.left.left
  set c := cq cst F q with hc
  have R28 : 2800 ≤ q.R₀ := (le_max_left _ _).trans hq.right.R.2
  have hR : R c ≤ q.R₀ := (le_max_right _ _).trans hq.right.R.2
  have hG : c.Ok ∧ 256 ≤ c.Cv := ⟨ok, by rw [cv]; exact hv⟩
  have hR' : R c = (sinvC c hG.1 hG.2).choose := dif_pos hG
  obtain ⟨-, sv⟩ := (sinvC c hG.1 hG.2).choose_spec
  rw [hR'] at hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold FH.C.Cst.Rj FHG.Rj; rw [e1]
  have mo : ∀ i j, i ≤ j → FHG.Rj F q i ≤ FHG.Rj F q j := fun i j h => Rj_mono hF (by linarith : 0 < q.R₀) j h
  have R0' : FHG.Rj F q 0 = q.R₀ := by unfold FHG.Rj; rw [pow_zero, mul_one]
  have R2 : ∀ i, 2800 ≤ FHG.Rj F q i := fun i => R28.trans (R0' ▸ mo 0 i (Nat.zero_le _))
  have κ0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  obtain ⟨n1, n2⟩ := sid_ge (FHG.Rj F q k)
  show prefTB D b cst F q μ m d J k y g = prefTB D b cst F q μ m (sid (FHG.Rj F q k)) (sid (FHG.Rj F q k)) k y g
  set n := sid (FHG.Rj F q k)
  -- supports of potentials are balls
  have big : ∀ (d J : ℕ) [NeZero d] [NeZero J], 200 * FHG.Rj F q k ≤ d → 200 * FHG.Rj F q k ≤ J → ∀ X, fits d J X → ∀ u, hul (d := d) (J := J) ((stB D b cst F q μ m d J y.hor g k).1.sup u) = img d J X → ∃ i, i < k ∧ (FH.cdiam X : ℝ) ≤ 9 * FHG.Rj F q i := by
    intro d J _ _ hd hJ X hf u hu
    obtain ⟨i, hi, b', e⟩ := sup_ball c q.R₀ (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)) k u
    have a1 := R2 i; have a2 := mo i k hi.le
    have e' : (stB D b cst F q μ m d J y.hor g k).1.sup u = Bl b' (4 * FHG.Rj F q i) := by rw [← eR]; exact e
    rw [e'] at hu
    exact ⟨i, hi, (wid hf hu (by linarith) (by linarith) (by linarith)).trans (by linarith)⟩
  rcases k with _ | k
  · funext X h mk
    have z : ∀ (d J : ℕ) [NeZero d] [NeZero J], prefTB D b cst F q μ m d J 0 y g X h mk = 0 := by
      intro d J _ _
      unfold prefTB valB
      split_ifs
      · rfl
      · haveI : IsEmpty (stB D b cst F q μ m d J y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
        exact tsum_empty
      · rfl
      · rfl
    rw [z, z]
  funext X h mk
  by_cases hp : g = 0 ∧ pinIn X h
  · unfold prefTB; rw [if_pos hp, if_pos hp]
  by_cases hX : X.Nonempty ∧ (FH.cdiam X : ℝ) ≤ 9 * FHG.Rj F q k
  swap
  · have z : ∀ (d J : ℕ) [NeZero d] [NeZero J], 200 * FHG.Rj F q (k + 1) ≤ d → 200 * FHG.Rj F q (k + 1) ≤ J → prefTB D b cst F q μ m d J (k + 1) y g X h mk = 0 := by
      intro d J _ _ hd hJ
      unfold prefTB; rw [if_neg hp]
      split_ifs with hf
      · unfold valB; split_ifs with w
        · refine (tsum_congr fun u => if_neg fun hu => hX ⟨hf.1, ?_⟩).trans tsum_zero
          obtain ⟨i, hi, h⟩ := big d J hd hJ X hf u hu
          exact h.trans (by linarith [mo i k (by omega)])
        · rfl
      · rfl
    rw [z d J hd hJ, z n n n1 n1]
  obtain ⟨X0, Xd⟩ := hX
  have r3 := R2 k; have r4 := mo k (k + 1) (Nat.le_succ k)
  have ft : ∀ (d J : ℕ) [NeZero d] [NeZero J], 200 * FHG.Rj F q (k + 1) ≤ d → 200 * FHG.Rj F q (k + 1) ≤ J → fits d J X := fun d J _ _ hd hJ =>
    fits_small X0 (by have : (4 * FH.cdiam X + 16 : ℝ) ≤ d := by linarith
                      exact_mod_cast this) (by have : (4 * FH.cdiam X + 16 : ℝ) ≤ J := by linarith
                                               exact_mod_cast this)
  have f1 := ft d J hd hJ; have f2 := ft n n n1 n1
  obtain ⟨I, r, hF0, w1, w2, w3, w4⟩ := h2 F hF hτ q hq.left.right μ m g k g0 g1 d J n n y.hor ed eJ n2 n2 hd hJ n1 n1 X X0 Xd
  obtain ⟨w4, w5⟩ := w4 h mk
  have n4 : ∀ (d : ℕ), 200 * FHG.Rj F q (k + 1) ≤ d → 4 ≤ d := fun d hd => (by exact_mod_cast (show (4:ℝ) ≤ d by linarith [R2 (k + 1)]))
  have F1 := fun a => fam0 (J := J) hD b hq.left.left.e.1 (Pm' D F q μ m) y.hor ed (n4 d hd) c κ0 g R28 a
  have F2 := fun a => fam0 (J := n) hD b hq.left.left.e.1 (Pm' D F q μ m) y.hor n2 (n4 n n1) c κ0 g R28 a
  have v1 := sv q.R₀ hR d J (Pm' D F q μ m) y.hor g _ (fun a => (F1 a).1) (fun a => (F1 a).2)
  have v2 := sv q.R₀ hR n n (Pm' D F q μ m) y.hor g _ (fun a => (F2 a).1) (fun a => (F2 a).2)
  obtain ⟨ru, rf, hU, -⟩ := stage_iso I c q.R₀ hF0 (k + 1) (fun i hi => by rw [eR]; exact ⟨R0' ▸ mo 0 i (Nat.zero_le _), mo i k (by omega), by linarith [R2 i]⟩) (fun i _ => v1 i) (fun i _ => v2 i) (k + 1) le_rfl
  unfold prefTB
  rw [if_neg hp, if_neg hp, if_pos f1, if_pos f2]
  unfold valB
  by_cases w : ∃ ω : HB d J, Shw (Sc d J X) (h.shift (sA d X) (sT J X)) ω
  swap
  · rw [dif_neg w, dif_neg fun w' => w (w4.2 w')]
  have w' := w4.1 w
  rw [dif_pos w, dif_pos w']
  refine hU.bi.tsum (fun u hu => w1 _ (by by_contra h; exact hu (if_neg h))) (fun u hu => w2 _ (by by_contra h; exact hu (if_neg h))) fun u u' huu => ?_
  obtain ⟨s1, s2⟩ := hU.sub u u' huu
  have key := w3 _ s1
  have s3 : hul (d := n) (J := n) ((stB D b cst F q μ m n n y.hor g (k + 1)).1.sup u') = img n n X ↔ hul (d := d) (J := J) ((stB D b cst F q μ m d J y.hor g (k + 1)).1.sup u) = img d J X := by
    refine Iff.trans (Eq.congr_left (congrArg (fun S => hul (d := n) (J := n) S) (s2.trans ?_))) key.symm
    exact congrArg (fun i => @Finset.image _ _ i I.φ _) (Subsingleton.elim _ _)
  by_cases hh : hul (d := d) (J := J) ((stB D b cst F q μ m d J y.hor g (k + 1)).1.sup u) = img d J X
  · have hh' := s3.2 hh
    rw [if_pos hh, if_pos hh']
    exact congrArg Complex.re (hU.val u u' huu _ _ (w5 _ _ w.choose_spec w'.choose_spec _ hh) _)
  · have hh' := fun e => hh (s3.1 e)
    rw [if_neg hh, if_neg hh']
end main
end FH.CN
#print axioms FH.CN.canB6_of
