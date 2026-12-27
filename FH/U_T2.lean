/-
FH.U_T2: FH.T_J1 and FH.T_J2 for the repaired notions: `TorusInputs` and the steps 1, 2, 6 of J.3. G.17 is supplied also at the sides `vD`,
`v ∈ [1/2,1]`, for the prefix of `D` (needed by F.20 at `(1-Ad)D`, l. 3868).
No axioms, no `sorry`.
-/
import FH.R8_Top
import FH.U_T1
import FH.U_GAll
import FH.T_J2
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T.U
open FH FHG
set_option linter.unusedSectionVars false
variable [FHGR.U.Item3]
section
variable (rk : FHG.RankRule) (M : Model) (F : Fix3)
variable {F}
variable (F)
/-- the four assertions of J.1. `Pre`: Theorem C.11 at `D`, with the tails of B.D5 to all prior sides -/
def As (q : ℕ → Par) : J.Asserts where
  Pre n ε D := AllS M F q n ε D fun μ _ => FHGR.U.PotOkM (q n).ε₀ (Pref M F (Par.at (q n) ε) μ D) ∧ ∀ s, 3 / 2 * (q n).Df ≤ s → s ≤ (1 - F.X.cgap) * D →
    TailLe (Pref M F (Par.at (q n) ε) μ D) (Pref M F (Par.at (q n) ε) μ s) s (1 / 100)
  Lo n ε D := AllS M F q n ε D fun μ m => FHGR.U.LowerAt (prm M F (Par.at (q n) ε) μ m) (Pref M F (Par.at (q n) ε) μ D) F.X.Cadm D
  P n ε D := AllS M F q n ε D fun μ m => FHGR.U.AssertP rk F.X (prm M F (Par.at (q n) ε) μ m) (q n).Λ (q n).r₀ (Pref M F (Par.at (q n) ε) μ D) D
  F n ε D := AllS M F q n ε D fun μ m => FHGR.U.AssertFv rk F.X (prm M F (Par.at (q n) ε) μ m) (q n).Λ (q n).r₀ (Pref M F (Par.at (q n) ε) μ D) D
/-- the torus statements: (F29) with constant `cF n`; the pressure clause of G.9; Theorem G.10 with all earlier local estimates (all allowed `𝖩`); Part H for `β ∈ [L²,2L²]`, `β/τ ∈ 2Lℕ` -/
def To (h : HC) (C9 : ℝ) (q : ℕ → Par) (cF : ℕ → ℝ) : J.Torus where
  F19 n ε s := AllS M F q n ε s fun μ m => FHGR.U.F19At rk M F (Par.at (q n) ε) μ m (cF n) s
  G9 n ε d := AllS M F q n ε d fun μ m => ∀ J, TorOk F d J →
    |Real.log (Zp M F (Par.at (q n) ε) μ m d J 0).toReal - (prm M F (Par.at (q n) ε) μ m).p * tvol d J| ≤ C9 * F.Cp * (d : ℝ) ^ 2
  G10 n ε L := AllS M F q n ε L fun μ m => FH.T.U.TopWithLC rk M F (Par.at (q n) ε) μ m L
  H n ε L := ∀ β, (L : ℝ) ^ 2 ≤ β → β ≤ 2 * (L : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * L * k) → PartH M F (Par.at (q n) ε) h L β
end
/-- Theorem D.4 for the tuples used (l. 3139): it is unconditional, `D4` is its form in G_Defs -/
def D4all (M : Model) (F : Fix3) (t : Thr) (s₀ : ℝ) : Prop := ∀ q : Par, q.Ok F t → ∀ D μ m, 1 ≤ D → InI M F q D μ → Sub M q.ε μ m → FHGR.U.D4 F q (M := M) s₀ μ m
/-- Part H with the preceding local conditions and the constants `h` shown: `h` is microscopic, so `C_per` of G.14 and then `C₁ ≥ 8C_per` may depend on it -/
def PartHat (rk : FHG.RankRule) (M : Model) (h : HC) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr, ∀ q : Par, ∃ L0 : ℝ, ∀ ε, Par.Ok F t { q with ε := ε } →
  ∀ R : ℕ, L0 ≤ R → Even R → (∀ μ m, InI M F q R μ → Sub M ε μ m → FH.T.U.TopWithLC rk M F { q with ε := ε } μ m R ∧
      FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ R)) →
  ∀ β, (R : ℝ) ^ 2 ≤ β → β ≤ 2 * (R : ℝ) ^ 2 → (∃ k : ℕ, β / M.τ = 2 * R * k) → PartH M F { q with ε := ε } h R β
variable {rk : FHG.RankRule} {M : Model} {F : Fix3}
/-- the local inputs of Part G at one slope of `I_R` from the assertions for all slopes at sides `≤ S ≤ R` -/
theorem inp_of_upTo (hF : F.Ok) (hM : M.Ok) {CK : ℝ} {t t4 : Thr} {q : ℕ → Par} {hb hD} {s₀ : ℝ} (h4 : D4all M F t4 s₀) {n : ℕ} {ε S R μ m : ℝ}
    (hq : (Par.at (q n) ε).Ok F t4) (hU : (As rk M F q).UpTo (Chof hF CK t q hb hD) n ε S) (hR : S ≤ R) (R1 : 1 ≤ R)
    (hμ : InI M F (q n) R μ) (hm : Sub M ε μ m) : FHGR.U.Inp rk M F (Par.at (q n) ε) s₀ μ m S := by
  refine ⟨fun s a b => ?_, h4 _ hq R μ m R1 hμ hm⟩
  have s0 : 0 < s := by have := hq.Df.2; linarith
  have i : InI M F (q n) s μ := InI.mono hF hM hq.e0.1 s0 (b.trans hR) hμ
  obtain ⟨x, y, z, w⟩ := hU s a b
  exact ⟨w μ m i hm, z μ m i hm, y μ m i hm, (x μ m i hm).1⟩
set_option maxHeartbeats 1000000 in
/-- **All four fields of `TorusInputs`** from the statements of Parts C, D, F, G, H. Order: items 1-3 (`F`, `s₀`), threshold `t`, `C_K`; then any sequence of
items 4; then `cF`, the constant of F.19, which may depend on `n`. -/
theorem torusInputs (hM : M.Ok) (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀)
    (f19 : FHGR.U.F_19 rk M) (g9 : FHGR.U.G_9 rk M) (g10 : FHGR.U.G_10L rk M) (c11 : FHGR.U.C11at rk M) {h : HC} (pH : PartHat rk M h) :
    ∃ (C9 : ℝ) (CK : ℝ) (t : Thr), ∀ t' : Thr, ∀ q : ℕ → Par, ∀ (hb : ∀ n, Base F (t.sup t') (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop),
      ∃ cF : ℕ → ℝ, (∀ n, 0 < cF n) ∧ J.TorusInputs (Chof hF CK (t.sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF) := by
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨C9, hC9, g9⟩ := g9
  obtain ⟨CK, hCK, t9, g9⟩ := g9 F hA hτ s₀
  obtain ⟨d9, g9⟩ := g9 1 one_pos 1
  obtain ⟨t1, f19⟩ := f19 F hA hτ s₀
  obtain ⟨t2, g10⟩ := g10 F hA hτ s₀
  obtain ⟨tLC, NLC, hLC⟩ := localTop_of_half rk M F hA hτ s₀
  obtain ⟨t3, c11⟩ := c11 F hA hτ s₀
  obtain ⟨t5, pH⟩ := pH F hA hτ
  refine ⟨C9, CK, (t4.sup t9).sup ((t1.sup (t2.sup tLC)).sup (t3.sup t5)), fun t' q hb hD => ?_⟩
  set Ch := Chof hF CK (((t4.sup t9).sup ((t1.sup (t2.sup tLC)).sup (t3.sup t5))).sup t') q hb hD
  have ok : ∀ n ε, 0 < ε → ε < Ch.e' n → (Par.at (q n) ε).Ok F ((t4.sup t9).sup ((t1.sup (t2.sup tLC)).sup (t3.sup t5))) := fun n ε a b => ((hb n).ok a b).left
  choose c c0 s1 f19 using fun n => f19 (q n)
  have gap := hF.x.gap.1
  have gap' : F.X.cgap ≤ 1 / 4 := hF.x.gap.2.trans (min_le_right _ _)
  refine ⟨c, c0, ⟨fun n => ⟨max 1 (s1 n), fun ε s a b hs hS μ m hμ hm => ?_⟩, ?_, ⟨1024, by norm_num, fun n => ?_⟩, fun n => ?_⟩⟩
  · have o := ok n ε a b
    have s0 : 1 ≤ s := (le_max_left _ _).trans hs
    exact f19 n s ((le_max_right _ _).trans hs) ε μ m hμ hm ⟨o.right.left.left, inp_of_upTo hF hM h4 o.left.left hS (by nlinarith) s0 hμ hm⟩
  · obtain ⟨g, hg⟩ := J.g9side_small (Kof hF CK) 1 one_pos
    refine ⟨max (max g d9) 1, fun n ε d a b hd hev hU μ m hμ hm J hJ => ?_⟩
    have o := ok n ε a b
    have d1 : g ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
    have d2 : d9 ≤ d := ((le_max_right _ _).trans (le_max_left _ _)).trans hd
    have d3 : (1 : ℝ) ≤ d := by exact_mod_cast (le_max_right _ _).trans hd
    have i := inp_of_upTo hF hM h4 o.left.left hU (by have := hg d d1; linarith) d3 hμ hm
    refine (g9 _ o.left.right μ m d J d2 ⟨hJ, hμ, hm, i.mono ?_⟩).2.2
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · obtain ⟨L0, g10⟩ := g10 (2 * b₀) dvd_rfl (by norm_num [b₀]) (q n) (c n) (c0 n)
    refine ⟨max (max L0 2048) NLC, fun ε L a b hL' hev hU hF19 _ μ m hμ hm => ?_⟩
    have hL := (le_max_left _ _).trans hL'
    have o := ok n ε a b
    have l1 : (2048 : ℝ) ≤ L := by exact_mod_cast (le_max_right _ _).trans hL
    have el1 : (ellOf (2 * b₀) L : ℝ) ≤ L / 2 := by
      have : ellOf (2 * b₀) L ≤ L / 2 := Nat.mul_div_le _ _
      calc (ellOf (2 * b₀) L : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by exact_mod_cast this
        _ ≤ L / 2 := Nat.cast_div_le
    have el2 : (L : ℝ) / 2 - 1024 ≤ ellOf (2 * b₀) L := by
      have : L ≤ 2 * ellOf (2 * b₀) L + 2048 := by simp only [ellOf, b₀]; omega
      have : (L : ℝ) ≤ 2 * ellOf (2 * b₀) L + 2048 := by exact_mod_cast this
      linarith
    have elp : (0 : ℝ) < ellOf (2 * b₀) L := by
      have h2 : 2048 ≤ L := (le_max_right _ _).trans hL
      have : 512 ≤ ellOf (2 * b₀) L := by simp only [ellOf, b₀]; omega
      have : (512 : ℝ) ≤ ellOf (2 * b₀) L := by exact_mod_cast this
      linarith
    have hin := inp_of_upTo hF hM h4 o.left.left hU (by linarith) (by linarith) hμ hm
    refine ⟨fun J hJ hJ0 => ?_, hLC _ o.right.left.right.right μ m L ((le_max_right _ _).trans hL') hμ hm hin⟩
    exact g10 ε o.right.left.right.left μ m L J ((le_max_left _ _).trans hL) hev hJ hJ0 hμ hm hin
      (hF19 _ el2 el1 μ m (InI.mono hF hM o.e0.1 elp (by linarith) hμ) hm)
  · obtain ⟨L3, c11⟩ := c11 (q n)
    obtain ⟨L4, pH⟩ := pH (q n)
    obtain ⟨N, hN⟩ := exists_nat_ge (max 2 (max L3 L4))
    refine ⟨N, fun ε L a b hL hev hU hG β b1 b2 b3 => ?_⟩
    have o := ok n ε a b
    have l : max 2 (max L3 L4) ≤ (L : ℝ) := hN.trans (by exact_mod_cast hL)
    have l2 : (2 : ℝ) ≤ L := (le_max_left _ _).trans l
    refine pH ε o.right.right.right L ((le_max_right _ _).trans ((le_max_right _ _).trans l)) hev (fun μ m hμ hm => ⟨hG μ m hμ hm, ?_⟩) β b1 b2 b3
    exact c11 ε o.right.right.left L ((le_max_left _ _).trans ((le_max_right _ _).trans l)) μ m hμ hm
      (inp_of_upTo hF hM h4 o.left.left hU (by linarith) (by linarith) hμ hm)
/-- the upper bound (G35) at side `Q.s` for all walls, prices and fields -/
def U17 (M : Model) (F : Fix3) (q : Par) (μ m D : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : FHG.ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), Q.s = D →
  Q.IsCube → FHGR.U.WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (FHGR.Zu M F q μ m Q.s (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + F.X.C₁ / 4 * sq3 b * Q.vol +
      F.X.C₂ / 4 * Q.s ^ (2 + F.σ))
/-- the upper bound (G35) at side `s ≤ D` for the prefix of `D`, all walls, prices and fields; loss `1/100` from the change of prefix -/
def U17t (M : Model) (F : Fix3) (q : Par) (μ m D s : ℝ) : Prop := ∀ (Q : Box) (lam : Record) (ext : FHG.ExtM) (H Hact : ℝ≥0∞) (b : Fin 3 → ℝ), Q.s = s →
  Q.IsCube → FHGR.U.WallOk Q lam ext → B10 (prm M F q μ m) Q.s H b → er (1 / 2 * cstar F.X.P₀ * Q.s ^ F.ξ) ≤ H → B9 (prm M F q μ m) Q.s H Hact →
    upper (FHGR.Zu M F q μ m D (gOf Hact) b ext Q lam fun _ => 1) ((prm M F q μ m).p * Q.vol + F.X.C₁ / 4 * sq3 b * Q.vol +
      F.X.C₂ / 4 * Q.s ^ (2 + F.σ) + 1 / 100)
theorem spr_le {rk : FHG.RankRule} {M : Model} {F : Fix3} {q : Par} {t : Thr} {s₀ D D' : ℝ} (hF : F.Ok) (h : FHGR.U.SPrAll rk M F q t s₀ D) (hD : D' ≤ D) :
    FHGR.U.SPrAll rk M F q t s₀ D' :=
  ⟨h.1, fun s μ m a b => h.2.1 s μ m a (b.trans (mul_le_mul_of_nonneg_left hD (by linarith [hF.x.gap.2.trans (min_le_right _ _)]))), h.2.2⟩
theorem U17t.of {M : Model} {F : Fix3} {q : Par} {μ m D s : ℝ} (h : U17 M F q μ m s) (ht : TailLe (Pref M F q μ D) (Pref M F q μ s) s (1 / 100)) :
    U17t M F q μ m D s := by
  intro Q lam ext H Ha b a1 a2 a3 a4 a5 a6
  have k := h Q lam ext H Ha b a1 a2 a3 a4 a5 a6
  unfold FHGR.Zu at k ⊢
  rw [← zoF_eq] at k ⊢
  rw [a1] at k ⊢
  exact upper_tail (zoF_tail ht a2 a1 _ _ _ _ _ _) k
/-- Theorem G.17, second clause -/
def G_17c (rk : FHG.RankRule) (M : Model) (h : HC) (Cper e2s : ℝ) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m D, D0 ≤ D → FHGR.U.SPrAll rk M F q t s₀ D → InI M F q D μ → Sub M q.ε μ m →
    (∀ d : ℕ, Even d → (1 - 4 * e) * D ≤ d → (d : ℝ) ≤ (1 - e) * D → FHGR.Hyp14 M F q h e2s L₁ μ d d) → U17 M F q μ m D
/-- the conclusion of G.20 along `c` for the density `qq` -/
def U20 (M : Model) (F : Fix3) (c : ℕ → FHGR.Mem) (qq : (Fin 3 → ℝ) → ℝ) : Prop :=
  ∀ ρ : Fin 3 → ℝ, (∀ i, 0 < ρ i ∧ ρ i ≤ 1) → ∀ z, ∀ et > 0, ∀ᶠ n in atTop, ∀ (S : Box) (lam : Record) (ext : FHG.ExtM) (z0 : ℝ),
    S.OnLattice → |(S.L1 : ℝ) - ρ 0 * (c n).R| ≤ b₀ → |(S.L2 : ℝ) - ρ 1 * (c n).R| ≤ b₀ → |S.len - ρ 2 * (c n).R| ≤ b₀ → S.len ≤ (c n).R →
    (S.L1 : ℝ) ≤ (c n).R → (S.L2 : ℝ) ≤ (c n).R → FHGR.U.WallOk S lam ext → 0 ≤ z0 → z0 ≤ Real.exp (-((c n).R ^ F.X.κ₁)) →
      upper (FHGR.Zu M F (c n).q (c n).μ (c n).m (c n).R z0 (fun i => (c n).a F * z i) ext S lam fun _ => 1)
        (((c n).P F M).p * S.vol + (c n).a F ^ 2 * S.vol * (qq z + et))
/-- Theorem G.20 -/
def G_20c (rk : FHG.RankRule) (M : Model) (h : HC) (e2s : ℝ) : Prop := ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ c, FHGR.U.SeqG rk M F t h e2s s₀ c → ∀ qj qq, FHGR.QLim M F c qj qq → U20 M F c qq
theorem g17c_of {rk : FHG.RankRule} {M : Model} {h : HC} {Cper e2s : ℝ} (H : FHGR.U.G_17 rk M h Cper e2s) : G_17c rk M h Cper e2s := by
  intro F hF hτ s₀
  obtain ⟨C, hC, H⟩ := H
  obtain ⟨t, Cs, -, -, b⟩ := H F hF hτ s₀
  refine ⟨t, fun hC => ?_⟩
  obtain ⟨e, e0, e1, D0, k⟩ := b hC
  refine ⟨e, e0, e1, D0, fun q L₁ μ m D a1 a2 a3 a4 a5 Q lam ext H Ha b hQ c1 c2 c3 c4 c5 => ?_⟩
  subst hQ
  exact k q L₁ μ m Q lam ext H Ha b a1 a2 a3 a4 a5 c1 c2 c3 c4 c5
theorem g20c_of {rk : FHG.RankRule} {M : Model} {h : HC} {e2s : ℝ} (H : FHGR.U.G_20 rk M h e2s) : G_20c rk M h e2s := H
/-- NAMED. (C23), `n = 2`, with `ε₂(R₀) ≤ ε₂^*` by the choice of `R₀` (0.5): the threshold is `t.Rmin` -/
def Eps2N (rk : FHG.RankRule) (M : Model) : Prop := ∀ e2s > 0, ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∃ d0 : ℝ, ∀ q D, FHGR.U.SPrAll rk M F q t s₀ D →
  ∀ d J : ℕ, d0 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2
section
variable {rk : FHG.RankRule} {M : Model} {F : Fix3} {hF : F.Ok} {CK : ℝ} {T : Thr} {q : ℕ → Par} {hb : ∀ n, Base F T (q n)}
  {hD : Tendsto (fun n => (q n).Df) atTop atTop} {h : HC} {C9 : ℝ} {cF : ℕ → ℝ} {I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)}
theorem cand_ok {s : J.Sq} (hs : J.Cand _ _ _ I s) (k : ℕ) : (Par.at (q (s k).1) (s k).2.1).Ok F T :=
  (hb _).ok (hs.pos k) ((hs.small k).trans_le (min_le_left _ _))
/-- S-prior at the side `D_k` of a sequence of candidates, for all slopes -/
theorem cand_spr {t : Thr} {s₀ : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) {s : J.Sq} (hs : J.Cand _ _ _ I s) (k : ℕ) :
    FHGR.U.SPrAll rk M F (Par.at (q (s k).1) (s k).2.1) t s₀ (s k).2.2 := by
  refine ⟨hT _ (cand_ok hs k), fun d μ m a b hμ hm => ?_, fun d μ m a hμ hm => h4 _ (cand_ok hs k) d μ m a hμ hm⟩
  obtain ⟨x, y, z, w⟩ := hs.sprior _ _ _ k d a b
  exact ⟨w μ m hμ hm, z μ m hμ hm, y μ m hμ hm, (x μ m hμ hm).1⟩
/-- the number `L₁` of G.3 at a candidate -/
def L1k (I : J.TorusInputs (Chof hF CK T q hb hD) (As rk M F q) (To rk M F h C9 q cF)) (n : ℕ) : ℝ := ((max 1 (J.L₁ _ _ _ I n) : ℕ) : ℝ)
set_option maxHeartbeats 1000000 in
/-- **Step 2**: the hypotheses of Theorem G.14 (`FHGR.Hyp14`: (G7), anchor, `ε₂(R₀)`) at every torus of side `d₀ ≤ d ≤ D_k` -/
theorem hyp14_of (hM : M.Ok) {t : Thr} {e2s s₀ d1 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t)
    (e2 : ∀ q D, FHGR.U.SPrAll rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2) :
    ∃ d0 : ℝ, ∀ s, J.Cand _ _ _ I s → ∀ k (d Jt : ℕ), d0 ≤ d → (d : ℝ) ≤ (s k).2.2 → TorOk F d Jt → ∀ μ m, InI M F (q (s k).1) (s k).2.2 μ → Sub M (s k).2.1 μ m →
      FHGR.Hyp14 M F (Par.at (q (s k).1) (s k).2.1) h e2s (L1k I (s k).1) μ d Jt := by
  obtain ⟨t0, t1⟩ := hF.θ
  have τ0 := hM.pos.1
  obtain ⟨g, hg⟩ := J.g9side_small (Kof hF CK) (1 / 2) (by norm_num)
  refine ⟨max (max d1 g) (max (4 / F.θ) (max (4 * M.τ / F.θ) 1)), fun s hs k d Jt hd hdD hJ μ m hμ hm => ?_⟩
  have ok := cand_ok hs k
  have x1 : d1 ≤ d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd
  have x2 : g ≤ d := by exact_mod_cast ((le_max_right _ _).trans (le_max_left _ _)).trans hd
  have x3 : 4 / F.θ ≤ d := ((le_max_left _ _).trans (le_max_right _ _)).trans hd
  have x4 : 4 * M.τ / F.θ ≤ d := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have x5 : (1 : ℝ) ≤ d := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hd
  have L1 : (1 : ℝ) ≤ L1k I (s k).1 := by unfold L1k; exact_mod_cast le_max_left _ _
  have iD : InI M F (q (s k).1) d μ := InI.mono hF hM ok.e0.1 (by linarith) hdD hμ
  have gap : (Kof hF CK).cgap ≤ 1 / 4 := (Kof hF CK).cgap_le
  obtain ⟨-, G2, G3⟩ := J.supply_G14 _ _ _ I (hs.pos k) (hs.small k) (hs.sprior _ _ _ k) hdD (by have := hg d x2; nlinarith)
  change (s k).2.1 ≤ ((4 * L1k I (s k).1 / F.θ) ^ 4)⁻¹ at G2
  change 4 * L1k I (s k).1 / F.θ < d → ∃ R : ℕ, Even R ∧ F.θ * d / 2 ≤ R ∧ (R : ℝ) ≤ F.θ * d ∧ _ at G3
  refine ⟨?_, ?_, e2 _ _ (cand_spr h4 hT hs k) d Jt x1 hdD hJ μ m iD hm⟩
  · show (s k).2.1 ≤ Dst F (Par.at (q (s k).1) (s k).2.1) (L1k I (s k).1) ^ (-4 : ℝ)
    unfold Dst
    rcases max_choice ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ) with hh | hh
    · change _ ≤ (max ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ)) ^ (-4 : ℝ)
      rw [hh, ← Real.rpow_mul (show 0 ≤ (q (s k).1).ε₀ from le_of_lt ok.e0.1), show -F.A * -4 = 4 * F.A by ring]
      exact ok.e.2.1
    · change _ ≤ (max ((q (s k).1).ε₀ ^ (-F.A)) (4 * L1k I (s k).1 / F.θ)) ^ (-4 : ℝ)
      rw [hh, Real.rpow_neg (by positivity)]
      exact_mod_cast G2
  · by_cases hl : 4 * L1k I (s k).1 / F.θ < d
    · obtain ⟨R, hev, r1, r2, -, hH⟩ := G3 hl
      refine ⟨R, ⟨hev, r1, r2⟩, fun _ => ?_⟩
      have Rp : (0 : ℝ) < R := lt_of_lt_of_le (by positivity) r1
      have R2 : 2 * M.τ ≤ R := by rw [div_le_iff₀ t0] at x4; linarith
      set j := ⌈(R : ℝ) / (2 * M.τ)⌉₊
      have k1 : (R : ℝ) / (2 * M.τ) ≤ j := Nat.le_ceil _
      have k2 : (j : ℝ) < R / (2 * M.τ) + 1 := Nat.ceil_lt_add_one (by positivity)
      rw [div_le_iff₀ (by positivity)] at k1
      have k3 : (j : ℝ) * (2 * M.τ) < R + 2 * M.τ := by
        have := mul_lt_mul_of_pos_right k2 (show 0 < 2 * M.τ by positivity)
        rwa [add_mul, div_mul_cancel₀ _ (by positivity), one_mul] at this
      have b1 : (R : ℝ) ^ 2 ≤ 2 * R * j * M.τ := by nlinarith
      have b2 : 2 * R * j * M.τ ≤ 2 * (R : ℝ) ^ 2 := by nlinarith
      have b3 : ∃ i : ℕ, 2 * R * j * M.τ / M.τ = 2 * (R : ℝ) * i := ⟨j, by field_simp⟩
      exact ⟨2 * R * j * M.τ, ⟨hev, r1, r2, ⟨b1, b2⟩, b3⟩, hH _ b1 b2 b3⟩
    · obtain ⟨R, a, b, c⟩ := exists_R (F := F) (d := d) (by rw [div_le_iff₀ t0] at x3; linarith)
      exact ⟨R, ⟨a, b, c⟩, fun hh => absurd ((le_max_right _ _).trans_lt hh) hl⟩
/-- **Step 1** of J.3 from Theorem C.11 -/
theorem step1_of (hM : M.Ok) {t : Thr} {s₀ L0 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t)
    (hc : ∀ q : Par, ∀ ε D μ m, L0 ≤ D → InI M F q D μ → Sub M ε μ m → FHGR.U.SPr rk M F { q with ε := ε } t s₀ μ m D →
      FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ D) ∧ ∀ s, 3 / 2 * q.Df ≤ s → s ≤ (1 - F.X.cgap) * D →
        TailLe (Pref M F { q with ε := ε } μ D) (Pref M F { q with ε := ε } μ s) s (1 / 100))
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : J.NoFail (As rk M F q).Pre s := by
  intro hn
  obtain ⟨k, k1, k2⟩ := ((hs.D_tend.eventually_ge_atTop L0).and (hs.D_tend.eventually_ge_atTop 1)).exists
  refine hn k fun μ m hμ hm => ?_
  have g := hF.x.gap.1
  obtain ⟨a, b⟩ := hc _ _ _ μ m k1 hμ hm ⟨hT _ (cand_ok hs k), inp_of_upTo hF hM h4 (cand_ok hs k) (hs.sprior _ _ _ k) (by nlinarith [hF.x.gap.1, show (Kof hF CK).cgap = F.X.cgap from rfl]) k2 hμ hm⟩
  exact ⟨a, b⟩
variable (M F q) in
/-- concrete `G17` of `J.SeqSt`: eventually (G35) at `v D_k`, `v ∈ [1/2,1]`, for all slopes of `I_{D_k}` -/
def G17s (s : J.Sq) : Prop := ∀ v : ℝ, 1 / 2 ≤ v → v ≤ 1 → ∀ᶠ k in atTop, ∀ μ m, InI M F (q (s k).1) (s k).2.2 μ → Sub M (s k).2.1 μ m → U17t M F (Par.at (q (s k).1) (s k).2.1) μ m (s k).2.2 (v * (s k).2.2)
variable (M F q) in
/-- concrete `G20`: for all slopes along `s`, every subsequence, and every density (G36) of it: the same `q` that D.17 and D.19 use -/
def G20s (s : J.Sq) : Prop := ∀ μ m : ℕ → ℝ, (∀ k, InI M F (q (s k).1) (s k).2.2 (μ k) ∧ Sub M (s k).2.1 (μ k) (m k)) → ∀ φ : ℕ → ℕ, StrictMono φ → ∀ qj qq,
  FHGR.QLim M F (mem q (fun _ => 0) s μ m ∘ φ) qj qq → U20 M F (mem q (fun _ => 0) s μ m ∘ φ) qq
/-- **Step 6**, Theorem G.17 -/
theorem step6a_of (hM : M.Ok) {t1 t : Thr} {t7 : Thr} (hT7 : ∀ q : Par, q.Ok F T → q.Ok F t7) {e2s s₀ d1 Cper L0 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, FHGR.U.SPrAll rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (hC : 8 * Cper ≤ F.X.C₁) (h17 : 8 * Cper ≤ F.X.C₁ → ∃ e, 0 < e ∧ e ≤ 1 / 20 ∧ ∃ D0, ∀ q : Par, ∀ L₁ μ m D, D0 ≤ D → FHGR.U.SPrAll rk M F q t1 s₀ D → InI M F q D μ → Sub M q.ε μ m →
      (∀ d : ℕ, Even d → (1 - 4 * e) * D ≤ d → (d : ℝ) ≤ (1 - e) * D → FHGR.Hyp14 M F q h e2s L₁ μ d d) → U17 M F q μ m D)
    
    (hc : ∀ q : Par, ∀ ε D μ m, L0 ≤ D → InI M F q D μ → Sub M ε μ m → FHGR.U.SPr rk M F { q with ε := ε } t7 s₀ μ m D →
      FHGR.U.PotOkM q.ε₀ (Pref M F { q with ε := ε } μ D) ∧ ∀ s, 1 / 2 * q.Df ≤ s → s ≤ D →
        TailLe (Pref M F { q with ε := ε } μ D) (Pref M F { q with ε := ε } μ s) s (1 / 100))
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : G17s M F q s := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  obtain ⟨e, e0, e1, D0, h17⟩ := h17 hC
  intro v v0 v1
  filter_upwards [hs.D_tend.eventually_ge_atTop (2 * D0), hs.D_tend.eventually_ge_atTop (4 * d0), hs.D_tend.eventually_ge_atTop 1, hs.D_tend.eventually_ge_atTop L0,
    hs.D_tend.eventually_ge_atTop 0] with k k1 k2 k3 k4 k5 μ m hμ hm
  have ok := cand_ok hs k
  have vD : (s k).2.2 / 2 ≤ v * (s k).2.2 := by nlinarith
  have vD1 : v * (s k).2.2 ≤ (s k).2.2 := mul_le_of_le_one_left k5 v1
  have iv : InI M F (q (s k).1) (v * (s k).2.2) μ := InI.mono hF hM ok.e0.1 (by linarith) vD1 hμ
  have g := hF.x.gap.1
  have tl := (hc _ _ _ μ m k4 hμ hm ⟨hT7 _ ok, inp_of_upTo hF hM h4 ok (hs.sprior _ _ _ k) (by change (1 - F.X.cgap) * _ ≤ _; nlinarith) k3 hμ hm⟩).2
    (v * (s k).2.2) (by have : (q (s k).1).Df ≤ (s k).2.2 := hs.side k
                        change 1 / 2 * (q (s k).1).Df ≤ _
                        linarith) vD1
  refine U17t.of (h17 _ (L1k I (s k).1) μ m _ (by linarith) (spr_le hF (cand_spr h4 hT1 hs k) vD1) iv hm fun d hev a b => ?_) tl
  exact h14 s hs k d d (by nlinarith) (by nlinarith) ⟨hev, hev, le_rfl, by have := mul_le_mul_of_nonneg_right hF.cp (Nat.cast_nonneg (α := ℝ) d); linarith⟩ μ m hμ hm

/-- **Step 6**, Theorem G.20 -/
theorem step6b_of (hM : M.Ok) {t1 t : Thr} {e2s s₀ d1 : ℝ} (h4 : D4all M F T s₀) (hT : ∀ q : Par, q.Ok F T → q.Ok F t) (hT1 : ∀ q : Par, q.Ok F T → q.Ok F t1)
    (e2 : ∀ q D, FHGR.U.SPrAll rk M F q t s₀ D → ∀ d J : ℕ, d1 ≤ d → (d : ℝ) ≤ D → TorOk F d J → ∀ μ m, InI M F q d μ → Sub M q.ε μ m → ∃ e2 ≤ e2s, FHGR.Eps2 M F q μ d J e2)
    (h20 : ∀ c, FHGR.U.SeqG rk M F t1 h e2s s₀ c → ∀ qj qq, FHGR.QLim M F c qj qq → U20 M F c qq)
    {s : J.Sq} (hs : J.Cand _ _ _ I s) : G20s M F q s := by
  obtain ⟨d0, h14⟩ := hyp14_of (I := I) hM h4 hT e2
  intro μ m hμ φ hφ qj qq hq
  have g := hF.x.gap.1
  have S : FHGR.U.SeqG rk M F t1 h e2s s₀ (mem q (L1k I) s μ m ∘ φ) := by
    refine ⟨hs.D_tend.comp hφ.tendsto_atTop, fun n => cand_spr h4 hT1 hs (φ n), fun n => hμ (φ n), fun f f0 _ => ?_⟩
    have l := hs.D_tend.comp hφ.tendsto_atTop
    filter_upwards [l.eventually_ge_atTop (d0 / f), l.eventually_ge_atTop 0] with n n1 n2 d J hJ a b
    change d0 / f ≤ (s (φ n)).2.2 at n1
    change 0 ≤ (s (φ n)).2.2 at n2
    change f * (s (φ n)).2.2 ≤ d at a
    change (d : ℝ) ≤ (1 - F.X.cgap) * (s (φ n)).2.2 at b
    rw [div_le_iff₀ f0] at n1
    exact h14 s hs (φ n) d J (by linarith) (by nlinarith) hJ (μ (φ n)) (m (φ n)) (hμ _).1 (hμ _).2
  intro ρ hρ z et het
  exact h20 _ S qj qq hq ρ hρ z et het
end
/-- **The part of J.1–J.3 that rests on Parts C, F.19, G, H, with concrete statements.** Order: `h` (Part H), `C_per, ε₂^*`; then items 1–3 with
`8 C_per ≤ C₁`; one threshold `t`; any sequence of items 4 with `D_f → ∞`. The remaining fields of `SideInputs` (steps 3, 4, 7, 8) are those of
Parts D, E, F at the side `D`; `d17, d19, d20` are free here. -/
theorem J_from {rk : FHG.RankRule} {M : Model} (hM : M.Ok) (f19 : FHGR.U.F_19 rk M) (g9 : FHGR.U.G_9 rk M) (g10 : FHGR.U.G_10L rk M) (c11 : FHGR.U.C11at rk M)
    (c11t : FHGR.U.C11tl rk M) (e2 : Eps2N rk M) {h : HC} (pH : PartHat rk M h) {Cper e2s : ℝ} (he2 : 0 < e2s) (g17 : G_17c rk M h Cper e2s) (g20 : G_20c rk M h e2s)
    {F : Fix3} (hF : F.Ok) (hA : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (hC : 8 * Cper ≤ F.X.C₁) {s₀ : ℝ} (h4 : ∃ t, D4all M F t s₀) :
    ∃ (C9 : ℝ) (CK : ℝ) (t : Thr), ∀ t' : Thr, ∀ q : ℕ → Par, ∀ (hb : ∀ n, Base F (t.sup t') (q n)) (hD : Tendsto (fun n => (q n).Df) atTop atTop),
      ∃ (cF : ℕ → ℝ) (I : J.TorusInputs (Chof hF CK (t.sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF)), (∀ n, 0 < cF n) ∧
        ∀ s, J.Cand _ _ _ I s → J.NoFail (As rk M F q).Pre s ∧ G17s M F q s ∧ G20s M F q s := by
  obtain ⟨C9, CK, t0, H⟩ := torusInputs hM hF hA hτ h4 f19 g9 g10 c11 pH
  obtain ⟨t4, h4⟩ := h4
  obtain ⟨t7, L7, c11s⟩ := c11t F hA hτ s₀
  obtain ⟨t1, L0, c11t⟩ := c11t.tail F hA hτ s₀
  obtain ⟨t2, d1, e2⟩ := e2 e2s he2 F hA hτ s₀
  obtain ⟨t3, g17⟩ := g17 F hA hτ s₀
  obtain ⟨t5, g20⟩ := g20 F hA hτ s₀
  set t6 := t4.sup (t1.sup (t2.sup (t3.sup (t5.sup t7))))
  refine ⟨C9, CK, t0.sup t6, fun t' q hb hD => ?_⟩
  have hb' : ∀ n, Base F (t0.sup (t6.sup t')) (q n) := fun n => by
    obtain ⟨ε, o⟩ := hb n
    exact ⟨ε, o.assoc⟩
  obtain ⟨cF, h0, I⟩ := H (t6.sup t') q hb' hD
  have h4' : D4all M F ((t0.sup t6).sup t') s₀ := fun q hq => h4 q hq.left.right.left
  have I' : J.TorusInputs (Chof hF CK ((t0.sup t6).sup t') q hb hD) (As rk M F q) (To rk M F h C9 q cF) := by
    have e : Chof hF CK ((t0.sup t6).sup t') q hb hD = Chof hF CK (t0.sup (t6.sup t')) q hb' hD := by
      unfold Chof
      congr 1
      funext n
      unfold e0of Thr.sup
      simp only [min_assoc]
    rw [e]; exact I
  exact ⟨cF, I', h0, fun s hs => ⟨step1_of hM h4' (fun q hq => hq.left.right.right.left) c11t hs,
    step6a_of hM (fun q hq => hq.left.right.right.right.right.right.right) h4' (fun q hq => hq.left.right.right.right.left) (fun q hq => hq.left.right.right.right.right.left) e2 hC g17 c11s hs,
    step6b_of hM h4' (fun q hq => hq.left.right.right.right.left) (fun q hq => hq.left.right.right.right.right.right.left) e2 g20 hs⟩⟩
end FH.T.U
#print axioms FH.T.U.torusInputs
#print axioms FH.T.U.hyp14_of
#print axioms FH.T.U.step6a_of
#print axioms FH.T.U.J_from
