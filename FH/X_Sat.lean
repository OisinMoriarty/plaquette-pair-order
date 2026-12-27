/-
FH.X_Sat: NON-VACUITY of the corrected Lemma D.8′ (`D_8'_c`). For concrete constants (`exP`, `exC`), the zero potential, a concrete palette with two slots and a cube of dyadic side:
(1) all hypotheses hold for a record with an inherited half-action `c → e` (raw face `x₁ = 0`), a half-action `e → c` on the standard face `x₂ = 0`, and two added actions `c → d`, `d → c`
on the raw face, all at one site, at four different times; (2) without the added actions also the conclusion holds (the box is its own decomposition).
`D8form Con` is `D_8'_c` with its conclusion replaced by `Con` (`D8form_eq` is `rfl`), so `¬ D8form (fun … => False)` says that the hypotheses can be satisfied for all constants
that the lemma may choose. No axioms, no `sorry`.
-/
import FH.X_D8
import FH.V_D8s
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.X
open FH FH.DR FH.V Letter FH.Fin

/-- conclusion of `D_8'_c` -/
def Concl8 (Pal : Palette) (c : DConst) (rs C₁ Cρ CB C : ℝ) (S : State) (h : ℝ) (Q W : Box) (lamW : Record) (I : Finset Face) (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext) : Prop :=
  open Classical in
    ∃ R : RawDec, RawDecOk Pal S.P c h rs C₁ Cρ W lamW I v Ha T0 N0 R ∧ DR.GlueDv S CB C₁ W lamW ext R ∧
      ∃ y : Fin R.nT → ℝ, (∀ t ∈ R.slots, ∀ i, ∀ e : Ext, e.ok (R.T i) (R.recT i t) →
          lower (y i) (Zfree S 0 e (R.T i) (R.recT i t))) ∧
        -∑ i, y i ≤ C * Q.s ^ (4 * S.P.σ) * ((1 + Q.s ^ (2 * S.P.σ)) * (Q.s ^ 2 +
            ∑ T ∈ (allTiles S.P.B W).filter (fun T => T.f ∈ I ∧ Bad S.P h W lamW T), T.width W ^ 3) + EL) +
          C * (max rs (2 * Q.s ^ ζ₀)) * Q.s ^ S.P.σ * Ttest / Q.s + C * rs ^ 3 * Q.s ^ 2 * Real.log Q.s

/-- `D_8'_c` with the conclusion `Con` -/
def D8form (P₀ : Params) (c : DConst) (Pal : Palette)
    (Con : DConst → ℝ → ℝ → ℝ → ℝ → ℝ → State → ℝ → Box → Box → Record → Finset Face → (Face → ℝ) → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Ext → Prop) : Prop :=
  ∃ cH > 0, ∃ C₁ Cρ : ℝ, 0 ≤ C₁ ∧ 0 ≤ Cρ ∧ ∀ k : ℝ, KOk P₀ c k → ∀ rs Csep : ℝ, 2 * (P₀.B : ℝ) ≤ rs →
  ∃ CB C L₀ : ℝ, ∀ (S : State), MOk P₀ (c.kk k) S → ∀ (h mult : ℝ) (Q W : Box) (lam lamW : Record) (I : Finset Face)
    (v : Face → ℝ) (Ha T0 N0 ζ₀ EL Ttest : ℝ) (ext : Ext),
    0 < h → h ≤ 2 * S.P.h₀ → 1 ≤ mult → mult ≤ 2 → L₀ ≤ Q.s → W.s ≤ Q.s → Near (c.kk k) W →
    rs ≤ W.s → ext.ok W lamW → I.Nonempty →
    (ζ₀ = S.P.ζ ∨ ζ₀ = 1 - 14 * S.P.σ) → 0 < Ttest → 0 ≤ EL →
    RootTests S.P mult (mult * S.P.C₀) ζ₀ EL Ttest Q lam → RawFrom S.P.B Q lam W lamW I →
    CondQ S.P Q lam → (∀ a ∈ lamW.added, ∀ t ∈ lam.clock, Q.s ^ (-Csep) ≤ |a.t - t|) →
    SlotsC Pal S.P Csep rs ζ₀ Q lam W lamW I →
    (∀ T ∈ allTiles S.P.B W, T.f ∈ I → Bad S.P h W lamW T → T.width W ≤ Q.s ^ ζ₀) →
    RawBox Pal S.P h W lamW I v → (∀ f ∉ I, |v f| ≤ Ha) → Ha ≤ cH →
    (∀ f ∉ I, f.opp ∉ I → |v f| ≤ T0) → (∀ f ∉ I, f.opp ∈ I → |v f| ≤ N0) →
    Con (c.kk k) rs C₁ Cρ CB C S h Q W lamW I v Ha T0 N0 ζ₀ EL Ttest ext

/-- fidelity: with the conclusion of the lemma it is `D_8'_c` -/
theorem D8form_eq (P₀ : Params) (c : DConst) (Pal : Palette) :
    D8form P₀ c Pal (fun c' rs C₁ Cρ CB C S h Q W lamW I v Ha T0 N0 ζ₀ EL Ttest ext => Concl8 Pal c' rs C₁ Cρ CB C S h Q W lamW I v Ha T0 N0 ζ₀ EL Ttest ext) = D_8'_c P₀ c Pal := rfl

/-- two slots, `[1/12, 1/6]` and `[1/4, 1/3]` -/
def pal2 : Palette := mkPal 2 (1 / 12) (by norm_num)
def ha0 : Action := ⟨1 / 2 + 1 / 12, ⟨(0, 0), .c, .e⟩, .x1lo, (((0 : ℤ) : ℝ), 1 / 2 + 1 / 12), .half⟩
def ha1 : Action := ⟨1 / 2 + 1 / 4, ⟨(0, 0), .e, .c⟩, .x2lo, (((0 : ℤ) : ℝ), 1 / 2 + 1 / 4), .half⟩
def pn0 : Action := ⟨1 / 2 + 1 / 48, ⟨(0, 0), .c, .d⟩, .x1lo, (((0 : ℤ) : ℝ), 1 / 2 + 1 / 48), .added⟩
def pn1 : Action := ⟨1 / 2 + 1 / 24, ⟨(0, 0), .d, .c⟩, .x1lo, (((0 : ℤ) : ℝ), 1 / 2 + 1 / 24), .added⟩
def pins (b : Bool) : List Action := if b then [pn0, pn1] else []
/-- record of the root (what the raw face shows) -/
def recR (w : Word) (b : Bool) : Record := ⟨w, w, ha0 :: pins b⟩
/-- record of the box -/
def recB (w : Word) (b : Bool) : Record := ⟨w, w, ha0 :: ha1 :: pins b⟩

theorem mem_recB {w : Word} {b : Bool} {a : Action} (h : a ∈ (recB w b).acts) : a = ha0 ∨ a = ha1 ∨ (b = true ∧ (a = pn0 ∨ a = pn1)) := by
  cases b <;> simpa [recB, pins] using h

open Classical in
theorem onTile_x1 (Q : Box) (w : Word) (b : Bool) {T : Tile} (hT : T.f = .x1lo) : onTile Q (recR w b) T = onTile Q (recB w b) T := by
  unfold onTile recR recB
  simp only [List.filter_cons]
  rw [if_neg (c := decide (ha1.f = T.f ∧ ha1.foot ∈ T.region Q) = true) (by simp [ha1, hT])]

open Classical in
theorem onTile_x2 (Q : Box) (w : Word) (b : Bool) {T : Tile} (hT : T.f = .x2lo) : onTile Q (recB w b) T = if ha1.foot ∈ T.region Q then [ha1] else [] := by
  unfold onTile recB
  have h0 : ∀ a : Action, a.f = .x1lo → ¬ (a.f = T.f ∧ a.foot ∈ T.region Q) := fun a ha h => by rw [ha, hT] at h; exact absurd h.1 (by decide)
  have hp : (pins b).filter (fun a => decide (a.f = T.f ∧ a.foot ∈ T.region Q)) = [] := by
    cases b
    · rfl
    · simp [pins, List.filter_cons, h0 pn0 rfl, h0 pn1 rfl]
  simp only [List.filter_cons, hp, h0 ha0 rfl, decide_false, Bool.false_eq_true, if_false]
  have e : ha1.f = T.f := by rw [hT]; rfl
  simp only [e, true_and, decide_eq_true_eq]

open Classical in
theorem onTile_no (Q : Box) (w : Word) (b : Bool) {T : Tile} (h1 : T.f ≠ .x1lo) (h2 : T.f ≠ .x2lo) : onTile Q (recB w b) T = [] := by
  unfold onTile
  rw [List.filter_eq_nil_iff]
  intro a ha
  have : a.f ≠ T.f := by
    rcases mem_recB ha with rfl | rfl | ⟨-, rfl | rfl⟩
    · exact fun h => h1 h.symm
    · exact fun h => h2 h.symm
    · exact fun h => h1 h.symm
    · exact fun h => h1 h.symm
  simp [this]

/-- every partial sum of charges is at most 4 -/
theorem dn_le {w : Word} {b : Bool} {l : List Action} (h : l.Sublist (recB w b).acts) : |((sumDn l : ℤ) : ℝ)| ≤ 4 := by
  have key : ∀ m : List Action, |sumDn m| ≤ (m.map fun a => |a.u.dn|).sum := by
    intro m
    induction m with
    | nil => simp [sumDn]
    | cons a m ih =>
      have : sumDn (a :: m) = a.u.dn + sumDn m := by simp [sumDn]
      rw [this]; simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans (by linarith)
  have h2 : (l.map fun a => |a.u.dn|).sum ≤ ((recB w b).acts.map fun a => |a.u.dn|).sum :=
    (h.map _).sum_le_sum fun x hx => by obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx; exact abs_nonneg _
  have h3 : ((recB w b).acts.map fun a => |a.u.dn|).sum ≤ 4 := by cases b <;> simp [recB, pins, ha0, ha1, pn0, pn1, Unit1.dn, Letter.n]
  exact_mod_cast (key l).trans (h2.trans h3)

/-- the state of the example: `ν = 1`, no potential -/
def exS1 : State := ⟨exP 1 0 one_pos, fun _ _ => 0, 1, 1, 1⟩
theorem exS1_ok : MOk (exP 1 0 one_pos) ((exC 0).kk 33792) exS1 :=
  ⟨exS_ok 1 0 0 one_pos (by simp) 1 1 1, fun _ _ _ _ => measurable_const⟩

/-- times: all four at distance at least `1/48` from each other and from the planes -/
theorem dist_pl {Q : Box} {J : ℕ} (h0 : Q.t0 = 1 / 2) (hQ : Q.len / 2 ^ J = 8192) {t : ℝ} (h1 : 1 / 2 + 1 / 48 ≤ t) (h2 : t ≤ 1 / 2 + 1 / 4) (k : ℕ) : 1 / 48 ≤ |t - tplane Q J k| := by
  have := plane_dist (Q := Q) (J := J) (u := t - 1 / 2) (B := 8192) hQ (by linarith) (by linarith) k
  rw [h0, add_sub_cancel] at this; linarith

set_option maxHeartbeats 4000000 in
/-- the common part: all hypotheses of the lemma for the record with (`b = true`) or without added actions, and the conclusion for `b = false` -/
theorem ex_all (b : Bool) (cH C₁ Cρ CB C L₀ : ℝ) (hcH : 0 < cH) (hC₁ : 0 ≤ C₁) : ∃ (Q : Box) (w : Word) (EL : ℝ),
    L₀ ≤ Q.s ∧ Near ((exC 0).kk 33792) Q ∧ (16384 : ℝ) ≤ Q.s ∧ 0 ≤ EL ∧
    RootTests exS1.P 1 (1 * exS1.P.C₀) exS1.P.ζ EL 1 Q (recR w b) ∧ RawFrom exS1.P.B Q (recR w b) Q (recB w b) {.x1lo} ∧ CondQ exS1.P Q (recR w b) ∧
    (∀ a ∈ (recB w b).added, ∀ t ∈ (recR w b).clock, Q.s ^ (-(1 : ℝ)) ≤ |a.t - t|) ∧ SlotsC pal2 exS1.P 1 16384 exS1.P.ζ Q (recR w b) Q (recB w b) {.x1lo} ∧
    (∀ T ∈ allTiles exS1.P.B Q, T.f ∈ ({.x1lo} : Finset Face) → ¬ Bad exS1.P exS1.P.h₀ Q (recB w b) T) ∧ RawBox pal2 exS1.P exS1.P.h₀ Q (recB w b) {.x1lo} 0 ∧
    (b = false → 1 ≤ Cρ → 0 ≤ CB → 0 ≤ C → Concl8 pal2 ((exC 0).kk 33792) 16384 C₁ Cρ CB C exS1 exS1.P.h₀ Q Q (recB w b) {.x1lo} 0 0 0 0 exS1.P.ζ EL 1 .open_) := by
  classical
  have eB : exS1.P.B = 8192 := by norm_num [exS1, exP]
  have eσ : exS1.P.σ = 1 / 1000 := rfl
  have eζ : exS1.P.ζ = 9 / 10 := rfl
  have eh : exS1.P.h₀ = 1 / 400 := rfl
  have eν : exS1.P.ν = 1 := rfl
  have eBr : (exS1.P.B : ℝ) = 8192 := by rw [eB]; norm_num
  have hd := exS1_ok.toStateOk.d1
  -- the side
  have hlim : Tendsto (fun n : ℕ => (8192 : ℝ) * 2 ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop (by norm_num)
  have hq : Tendsto (fun x : ℝ => Real.exp (-(x ^ (4 * exS1.P.σ)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_rpow_atTop (by rw [eσ]; norm_num))
  have hq2 : Tendsto (fun x : ℝ => x ^ (-(1 : ℝ))) atTop (𝓝 0) := tendsto_rpow_neg_atTop one_pos
  have hq3 : ∀ᶠ x : ℝ in atTop, 3 * x ^ exS1.P.ζ ≤ x := by
    filter_upwards [(tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 3, eventually_gt_atTop 0] with x h1 h2
    calc 3 * x ^ exS1.P.ζ ≤ x ^ (1 / 10 : ℝ) * x ^ exS1.P.ζ := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = x := by rw [← Real.rpow_add h2, eζ]; norm_num
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := ((hlim.eventually_ge_atTop L₀).and ((hlim.eventually_ge_atTop 16385).and
    ((hlim.eventually (hq.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num)))).and ((hlim.eventually (hq2.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 48 by norm_num)))).and
      (hlim.eventually hq3))))).exists
  have hBL2 : exS1.P.B * 2 ^ n = 2 ^ (13 + n) := by rw [eB, pow_add]; norm_num
  set a := 13 + n with ha
  have h0 : 0 < 2 ^ a := by positivity
  set W := exBox (2 ^ a) h0 with hW
  have hWs : W.s = 8192 * 2 ^ n := by
    show ((2 ^ a : ℕ) : ℝ) = _; rw [← hBL2, eB]; push_cast; ring
  have hWlen : W.len = W.s := rfl
  have hW0 : W.t0 = 1 / 2 := rfl
  have hB0 : 0 < exS1.P.B := by omega
  have hBW : (exS1.P.B : ℝ) ≤ W.s := by rw [hWs, eBr]; linarith
  have hW1 : 1 ≤ W.s := by rw [hWs]; linarith
  have hlast : lastLevel exS1.P.B W.s = n := by
    unfold lastLevel
    rw [hWs, eBr, mul_div_assoc, mul_comm, div_mul_cancel₀ _ (by norm_num : (8192 : ℝ) ≠ 0)]
    have : ((2 : ℝ) ^ n) = ((2 ^ n : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.floor_natCast, Nat.log_pow (by norm_num)]
  have hWdiv : W.len / 2 ^ lastLevel exS1.P.B W.s = 8192 := by
    rw [hlast, hWlen, hWs]; field_simp
  have h256L : 256 ∣ 2 ^ a := by rw [show 256 = 2 ^ 8 by norm_num]; exact pow_dvd_pow 2 (by omega)
  have h512 : 512 ≤ exS1.P.B := by omega
  have hBLn : exS1.P.B ≤ 2 ^ a := by rw [← hBL2]; exact Nat.le_mul_of_pos_right _ (by positivity)
  set w : Word := wJ pal2 h0 exS1.P.B with hw
  have h00 : ((0, 0) : Site) ∈ W.sites := by
    simp only [Box.sites, hW, exBox, Finset.mem_product, Finset.mem_Ico]; refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> · rw [zero_add]; exact_mod_cast h0
  have hthi : ∀ t : ℝ, t ≤ 1 / 2 + 1 / 4 → t < W.t1 := fun t ht => by unfold Box.t1; rw [hWlen, hW0]; linarith
  have htil : ∀ {T : Tile}, T ∈ allTiles exS1.P.B W → T.j ≤ n ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j := by
    intro T hT
    obtain ⟨h1, h2⟩ := mem_allTiles hT
    exact ⟨hlast ▸ h1, (mem_tilesAt_D.1 h2).2⟩
  have hreg := rec0_regular pal2 h0 (P := exS1.P) h256L h512 hBLn rfl
  have hwid : ∀ T ∈ allTiles exS1.P.B W, (8192 : ℝ) ≤ T.width W := fun T hT => by have := width_ge hB0 hBW hT; rwa [eBr] at this
  have htm : ∀ x ∈ (recB w b).acts, 1 / 2 + 1 / 48 ≤ x.t ∧ x.t ≤ 1 / 2 + 1 / 4 := fun x hx => by
    rcases mem_recB hx with rfl | rfl | ⟨-, rfl | rfl⟩ <;> norm_num [ha0, ha1, pn0, pn1]
  have hη : W.s ^ (-(1 : ℝ)) ≤ 1 / 48 := by rw [hWs]; exact hn4
  have hsubl : ∀ T, (onTile W (recB w b) T).Sublist (recB w b).acts := fun T => by unfold onTile; exact List.filter_sublist
  have hgood : ∀ T ∈ allTiles exS1.P.B W, T.f ∈ ({.x1lo} : Finset Face) → ¬ Bad exS1.P exS1.P.h₀ W (recB w b) T := by
    intro T hT hf
    have hf : T.f = .x1lo := by simpa using hf
    have h1 : 4 ≤ exS1.P.h₀ * T.width W ^ 2 := by rw [eh]; have := hwid T hT; nlinarith
    unfold Bad
    rw [if_neg (by rw [hf]; decide)]
    rintro ⟨θ, h | h⟩
    · exact absurd (h.trans_le (dn_le (List.filter_sublist.trans (hsubl T)))) (not_lt.2 h1)
    · exact absurd (h.trans_le (dn_le (List.filter_sublist.trans (hsubl T)))) (not_lt.2 h1)
  have hzero : tilesAt 0 ⊆ allTiles exS1.P.B W := by
    intro T hT
    unfold allTiles
    exact Finset.mem_biUnion.2 ⟨0, by simp, hT⟩
  have hnp : ∀ T ∈ allTiles exS1.P.B W, T.f.temporal = true → (NP W w T : ℝ) = (T.sites W).card := by
    intro T hT hf
    obtain ⟨j1, j2, j3⟩ := htil hT
    have h3 := (wJ_all pal2 h0 h256L h512 hBLn (lastLevel exS1.P.B ((2 ^ a : ℕ) : ℝ) - T.j) T.j T.f (T.k1, T.k2) hf
      (by have : lastLevel exS1.P.B ((2 ^ a : ℕ) : ℝ) = n := hlast
          omega) j2 j3).1
    have : siteSum W (fun x => ((w x).n : ℝ) - 1) T = NP W w T - (T.sites W).card := by simp [siteSum, NP, count]
    rw [this] at h3; linarith
  have hwf : WellFormed W (recB w b) := by
    intro x hx
    have ht := htm x hx
    rcases mem_recB hx with rfl | rfl | ⟨-, rfl | rfl⟩
    · exact ⟨h00, by rw [hW0]; linarith, hthi _ ht.2, fun _ => ⟨rfl, by simp [ha0, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · exact ⟨h00, by rw [hW0]; linarith, hthi _ ht.2, fun _ => ⟨rfl, by simp [ha1, Unit1.dn, Letter.n]⟩, fun _ => ⟨rfl, fun _ => rfl⟩⟩
    · exact ⟨h00, by rw [hW0]; linarith, hthi _ ht.2, fun h => absurd h (by simp [pn0]), fun h => absurd rfl h⟩
    · exact ⟨h00, by rw [hW0]; linarith, hthi _ ht.2, fun h => absurd h (by simp [pn1]), fun h => absurd rfl h⟩
  -- a tile of a lateral face with one action at height below the first plane
  have k2z : ∀ {T : Tile} {x : ℝ × ℝ}, T.j = lastLevel exS1.P.B W.s → (T.f = .x1lo ∨ T.f = .x2lo) → x.2 ≤ 1 / 2 + 1 / 4 → x ∈ T.region W → tplane W T.j T.k2 = 1 / 2 := by
    intro T x j1 hf hx h3
    have h4 : tplane W T.j T.k2 ≤ x.2 := by
      obtain ⟨f', j', k1, k2⟩ := T
      rcases hf with h | h <;> · simp only at h; subst h; exact h3.2.1
    have e : tplane W T.j T.k2 = 1 / 2 + T.k2 * 8192 := by unfold tplane; rw [← hWdiv, j1, hW0]; ring
    rw [e] at h4 ⊢
    have : T.k2 = 0 := by
      by_contra hne
      have h5 : (1 : ℝ) ≤ T.k2 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hne
      linarith
    rw [this]; simp
  have hface : ∀ f, f ≠ .x1lo ∨ b = false → RegFace pal2 exS1.P W (recB w b) f 0 := by
    intro f hf
    refine ⟨fun hft T hT hTf => ?_, fun hft T hT hTf => ?_, fun T hT hTf => ?_⟩
    · obtain ⟨j1, j2, j3⟩ := mem_tilesAt_D.1 hT
      unfold StdLateral
      by_cases h1 : T.f = .x1lo
      · have hb : b = false := hf.resolve_left fun h => h (hTf.symm.trans h1)
        subst hb
        have e : onTile W (recB w false) T = if ha0.foot ∈ T.region W then [ha0] else [] := by
          unfold onTile recB pins
          simp only [Bool.false_eq_true, if_false, List.filter_cons, List.filter_nil]
          rw [if_neg (c := decide (ha1.f = T.f ∧ ha1.foot ∈ T.region W) = true) (by simp [ha1, h1])]
          have e : ha0.f = T.f := by rw [h1]; rfl
          simp only [e, true_and, decide_eq_true_eq]
        rw [e]
        split_ifs with h2
        · refine ⟨⟨1, false, false, by simp [portLetters, ha0]⟩, fun x hx => ?_⟩
          rw [List.mem_singleton] at hx; subst hx
          rw [k2z j1 (.inl h1) (by norm_num [ha0]) h2]
          exact ⟨0, by norm_num [pal2, mkPal], by norm_num [pal2, mkPal, ha0], by norm_num [pal2, mkPal, ha0]⟩
        · exact ⟨⟨0, false, false, by simp [portLetters]⟩, fun x hx => absurd hx (by simp)⟩
      · by_cases h2 : T.f = .x2lo
        · rw [onTile_x2 W w b h2]
          split_ifs with h3
          · refine ⟨⟨-1, false, false, by simp [portLetters, ha1]⟩, fun x hx => ?_⟩
            rw [List.mem_singleton] at hx; subst hx
            rw [k2z j1 (.inr h2) (by norm_num [ha1]) h3]
            exact ⟨1, by norm_num [pal2, mkPal], by norm_num [pal2, mkPal, ha1], by norm_num [pal2, mkPal, ha1]⟩
          · exact ⟨⟨0, false, false, by simp [portLetters]⟩, fun x hx => absurd hx (by simp)⟩
        · rw [onTile_no W w b h1 h2]
          exact ⟨⟨0, false, false, by simp [portLetters]⟩, fun x hx => absurd hx (by simp)⟩
    · have := (hreg.face f).tem hft T hT hTf
      have e : (if f = .tlo then (recB w b).wlo else (recB w b).whi) = w := by split <;> rfl
      have e' : (if f = .tlo then (rec0 pal2 h0 exS1.P.B).wlo else (rec0 pal2 h0 exS1.P.B).whi) = w := by split <;> rfl
      rw [e]; rw [e'] at this
      exact this
    · rw [zero_mul, sub_zero]
      have h3 := dn_le (hsubl T)
      by_cases hft : T.f.temporal = true
      · have h1 := hnp T hT hft
        have h1' : (NP W (recB w b).whi T : ℝ) = (T.sites W).card := h1
        have h1'' : (NP W (recB w b).wlo T : ℝ) = (T.sites W).card := h1
        unfold flux
        rw [h1', h1'', eν]
        cases hh : T.f <;> rw [hh] at hft <;> simp only [Face.temporal, Bool.false_eq_true] at hft <;> simp only [one_mul, sub_self, neg_zero, zero_sub, abs_neg] <;> exact h3
      · unfold flux
        cases hh : T.f <;> rw [hh] at hft <;> simp only [Face.temporal, not_true_eq_false, not_false_eq_true, Bool.false_eq_true] at hft <;>
          simp only [abs_neg] <;> exact h3
  have hnet : netCount W (recB w b) = 0 := by cases b <;> simp [netCount, recB, pins, sumDn, ha0, ha1, pn0, pn1, Unit1.dn, Letter.n]
  have hpar : netParity W (recB w b) = 0 := by cases b <;> simp [netParity, recB, pins, ha0, ha1, pn0, pn1, Unit1.dpar, Letter.par]
  have hRB : RawBox pal2 exS1.P exS1.P.h₀ W (recB w b) {.x1lo} 0 :=
    ⟨hwf, fun f hf => hface f (.inl (by simpa using hf)), hnet, hpar, by decide, fun T hT hf => hgood T (hzero hT) hf⟩
  have hnear : Near ((exC 0).kk 33792) W := by
    have hK : 0 ≤ Kn ((exC 0).kk 33792) W.s := by
      unfold Kn
      have h1 := hd.k0
      have h2 := hd.cPb
      have h3 : (0 : ℝ) < b₀ := by norm_num [b₀]
      have h4 : 0 < ((exC 0).kk 33792).cP := h3.trans_le h2
      refine le_min (by nlinarith) ?_
      have : 0 ≤ W.s := by linarith
      positivity
    refine ⟨ex_lattice h0 h256L, ?_, ?_, ?_⟩ <;> · simp only [hW, exBox, sub_self, abs_zero]; exact hK
  have hclock : (recR w b).clock = [1 / 2 + 1 / 12] := by cases b <;> simp [Record.clock, recR, pins, ha0, pn0, pn1]
  have hadd : ∀ x ∈ (recB w b).added, x = pn0 ∨ x = pn1 := fun x hx => by
    cases b <;> simp [Record.added, recB, pins, ha0, ha1, pn0, pn1] at hx ⊢; exact hx
  have haddR : ∀ x ∈ (recR w b).added, x = pn0 ∨ x = pn1 := fun x hx => by
    cases b <;> simp [Record.added, recR, pins, ha0, pn0, pn1] at hx ⊢; exact hx
  have hdist : ∀ x ∈ (recB w b).acts, ∀ j : ℕ, W.s ^ (-(1 : ℝ)) ≤ |x.t - tplane W (lastLevel exS1.P.B W.s) j| := fun x hx j =>
    hη.trans (dist_pl hW0 hWdiv (htm x hx).1 (htm x hx).2 j)
  have hstdf : ∀ x ∈ (recB w b).acts, x.f ∉ ({.x1lo} : Finset Face) → x = ha1 := fun x hx hf => by
    rcases mem_recB hx with rfl | rfl | ⟨-, rfl | rfl⟩
    · exact absurd (by simp [ha0]) hf
    · rfl
    · exact absurd (by simp [pn0]) hf
    · exact absurd (by simp [pn1]) hf
  have hcad : ∀ x ∈ (recB w b).added, ∀ t ∈ (recR w b).clock, W.s ^ (-(1 : ℝ)) ≤ |x.t - t| := fun x hx t ht => by
    rw [hclock, List.mem_singleton] at ht; subst ht
    refine hη.trans ?_
    rcases hadd x hx with rfl | rfl <;> norm_num [pn0, pn1, abs_of_neg]
  have hKP : ∀ T, KP W (recR w b) T ≤ 3 := fun T => by
    unfold KP onTile
    refine (List.length_filter_le _ _).trans ?_
    cases b <;> simp [recR, pins]
  have hW00 : 0 ≤ W.s := by linarith
  have hroot : RootTests exS1.P 1 (1 * exS1.P.C₀) exS1.P.ζ (∑ T ∈ (allTiles exS1.P.B W).filter (fun T => T.width W ≤ 3 * W.s ^ exS1.P.ζ),
    T.width W * max 0 (KP W (recR w b) T - (1 * exS1.P.C₀) * W.s ^ (2 * exS1.P.σ) * T.width W ^ 2)) 1 W (recR w b) := by
    refine ⟨?_, ⟨⟨by rw [hclock]; simp, capOrd_of_nocap (by cases b <;> simp [recR, pins, ha0, pn0, pn1])⟩, fun r hr j _ => ?_⟩, ?_, le_rfl⟩
    · unfold test2
      have h2 : ((∑ T ∈ tilesAt (lastLevel exS1.P.B W.s), KP W (recR w b) T : ℕ) : ℝ) ≤ 3 * (tilesAt (lastLevel exS1.P.B W.s)).card := by
        have := Finset.sum_le_card_nsmul (tilesAt (lastLevel exS1.P.B W.s)) (KP W (recR w b)) 3 fun T _ => hKP T
        rw [smul_eq_mul, mul_comm] at this
        exact_mod_cast this
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (card_tilesAt _) (by norm_num))
      rw [hlast] at h3 ⊢
      have h4 : W.s ^ (2 : ℝ) ≤ W.s ^ (2 + 3 * exS1.P.σ) := Real.rpow_le_rpow_of_exponent_le hW1 (by rw [eσ]; norm_num)
      have h5 : (3 : ℝ) * (6 * 4 ^ n) ≤ W.s ^ (2 : ℝ) := by
        rw [Real.rpow_two, hWs, mul_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
        have : (0 : ℝ) < 4 ^ n := by positivity
        nlinarith
      simp only [one_mul]; linarith
    · rw [hclock, List.mem_singleton] at hr; subst hr
      refine le_trans ?_ (dist_pl hW0 hWdiv (by norm_num) (by norm_num) j)
      unfold qAp; rw [hWs]; exact hn3
    · rw [hclock]
      have : gaps [(1 / 2 + 1 / 12 : ℝ)] = [] := by simp [gaps]
      rw [this]
      simp only [List.map_nil, List.sum_nil]; positivity
  have hEL : 0 ≤ ∑ T ∈ (allTiles exS1.P.B W).filter (fun T => T.width W ≤ 3 * W.s ^ exS1.P.ζ),
      T.width W * max 0 ((KP W (recR w b) T : ℝ) - (1 * exS1.P.C₀) * W.s ^ (2 * exS1.P.σ) * T.width W ^ 2) := by
    refine Finset.sum_nonneg fun T hT => mul_nonneg ?_ (le_max_left _ _)
    have := hwid T (Finset.mem_filter.1 hT).1
    linarith
  have hdep : ∀ x : Action, x = pn0 ∨ x = pn1 → pinMove x.u.a x.u.a' = true ∧ faceDepth W x.f x.u.x x.t = 0 ∧ x.foot = faceFoot x.f x.u.x x.t := by
    rintro x (rfl | rfl)
    · exact ⟨rfl, by simp [faceDepth, pn0, hW, exBox], rfl⟩
    · exact ⟨rfl, by simp [faceDepth, pn1, hW, exBox], rfl⟩
  have hsep : SlotsC pal2 exS1.P 1 16384 exS1.P.ζ W (recR w b) W (recB w b) {.x1lo} := by
    refine ⟨by rw [hWs]; linarith, by rw [hWs]; exact hn5, ⟨SepStd.new ⟨fun x hx hf => ⟨fun r hr => ?_, fun j _ => hdist x hx j⟩, ?_⟩, fun x hx hf y hy => ?_, fun x hx hf => ?_, fun i hi => ⟨i, hi, rfl⟩,
      fun x hx hk => ?_, fun x hx => (hdep x (hadd x hx)).1, fun x hx => ?_, fun x hx => (hdep x (hadd x hx)).2.2, ?_, hcad, fun x hx j _ => ?_, ?_⟩⟩
    · rw [hstdf x hx hf]; rw [hclock, List.mem_singleton] at hr; subst hr
      refine hη.trans ?_; norm_num [ha1]
    · have hs1 : ∀ x : Action, x.f = .x1lo → ¬ x.f ∉ ({.x1lo} : Finset Face) := fun x h => by simp [h]
      cases b
      · simp only [recB, pins, Bool.false_eq_true, if_false, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact fun h => absurd h (hs1 _ rfl)
      · simp only [recB, pins, if_true, List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨fun h => absurd h (hs1 _ rfl), fun h => absurd h (hs1 _ rfl), fun h => absurd h (hs1 _ rfl)⟩, ⟨fun _ h => absurd h (hs1 _ rfl), fun _ h => absurd h (hs1 _ rfl)⟩,
          fun h => absurd h (hs1 _ rfl)⟩
    · rw [hstdf x hx hf.1]
      refine hη.trans ?_
      rcases haddR y hy with rfl | rfl <;> norm_num [ha1, pn0, pn1]
    · rw [hstdf x hx hf]; rfl
    · rcases mem_recB hx with rfl | rfl | ⟨-, rfl | rfl⟩ <;> simp [ha0, ha1, pn0, pn1] at hk
    · rw [(hdep x (hadd x hx)).2.1]; norm_num
    · cases b
      · simp [Record.added, recB, pins, ha0, ha1]
      · have : (recB w true).added = [pn0, pn1] := by simp [Record.added, recB, pins, ha0, ha1, pn0, pn1]
        rw [this]
        simp only [List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        refine hη.trans ?_; norm_num [pn0, pn1, abs_of_neg]
    · exact hdist x (List.mem_of_mem_filter hx) j
    · have hs1 : ∀ x : Action, x.f = .x1lo → ¬ x.f ∉ ({.x1lo} : Finset Face) := fun x h => by simp [h]
      unfold SiteGap
      cases b
      · simp only [recB, pins, Bool.false_eq_true, if_false, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact fun h => absurd h (hs1 _ rfl)
      · simp only [recB, pins, if_true, List.pairwise_cons, List.mem_cons, List.mem_singleton, forall_eq_or_imp, forall_eq, List.not_mem_nil, or_false, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        exact ⟨⟨fun h => absurd h (hs1 _ rfl), fun h => absurd h (hs1 _ rfl), fun h => absurd h (hs1 _ rfl)⟩, ⟨fun _ h => absurd h (hs1 _ rfl), fun _ h => absurd h (hs1 _ rfl)⟩,
          fun h => absurd h (hs1 _ rfl)⟩
  refine ⟨W, w, _, by rw [hWs]; exact hn1, hnear, by rw [hWs]; linarith, hEL, hroot, ?_, ?_, hcad, hsep, hgood, hRB, ?_⟩
  · exact fun T hT hf => ⟨T, hT, rfl, rfl, rfl, onTile_x1 W w b (by simpa using hf), fun _ => rfl, fun x _ => ⟨fun _ => rfl, fun _ => rfl⟩⟩
  · intro T hT
    have h1 : (nAdded W (recR w b) T : ℝ) ≤ 3 := by
      have : nAdded W (recR w b) T ≤ KP W (recR w b) T := List.length_filter_le _ _
      exact_mod_cast this.trans (hKP T)
    have h2 := hwid T hT
    unfold κad; rw [eh]; nlinarith
  · intro hb hρ hCB hC
    have hregW : Regular pal2 exS1.P W (recB w b) 0 := by
      refine ⟨hwf, fun x hx => ?_, fun f => hface f (.inr hb), ?_, hnet, hpar⟩
      · rcases mem_recB hx with rfl | rfl | ⟨h, -⟩
        · rfl
        · rfl
        · rw [hb] at h; exact absurd h (by simp)
      · subst hb
        simp only [recB, pins, Bool.false_eq_true, if_false, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
        intro _; norm_num [pal2, mkPal, ha0, ha1, abs_of_neg]
    refine ⟨⟨0, Fin.elim0, Fin.elim0, 1, fun _ => W, fun _ _ => recB w b, fun _ => 0, 0, Fin.elim0, fun i => i.elim0, Fin.elim0⟩, ?_, ?_, Fin.elim0, fun _ _ i => i.elim0, ?_⟩
    · refine ⟨fun i => i.elim0, by simp, fun _ => ⟨hnear, hBW, le_rfl, fun _ _ => hregW⟩, fun i => i.elim0, fun _ f => ?_, ⟨∅, by simp, by simp, fun _ => 0, by simp, ?_⟩, ?_,
        ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩, ?_, fun i => i.elim0⟩
      · have h1 : (0 : ℝ) ≤ ((exC 0).kk 33792).Cra := zero_le_one.trans hd.Cra1
        simp only [Pi.zero_apply, abs_zero]
        have := hd.h0pos
        positivity
      · simp only [Finset.sum_empty, add_zero]
        rw [show ((0 : ℝ) ^ 2) = 0 by norm_num]; simp only [zero_mul, Finset.sum_const_zero, zero_add]; positivity
      · simp only [Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul]
        have : 0 ≤ W.s ^ (2 + 20 * exS1.P.σ) := by positivity
        nlinarith
      · simp only [Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]; positivity
    · intro x y hxy
      have h1 := (hxy Fin.elim0 (fun i => i.elim0)).1 0 .open_ trivial
      refine le_trans ?_ h1
      rw [EReal.coe_le_coe_iff]
      have h2 : (0 : ℝ) ≤ (CB + C₁ * exS1.P.ε₀) * W.s ^ 2 * Real.log W.s := by
        have : exS1.P.ε₀ = 0 := rfl
        rw [this]; have := Real.log_nonneg hW1; positivity
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      linarith
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero]
      have h1 := Real.log_nonneg hW1
      have h2 : 0 ≤ ∑ T ∈ (allTiles exS1.P.B W).filter (fun T => T.f ∈ ({.x1lo} : Finset Face) ∧ Bad exS1.P exS1.P.h₀ W (recB w b) T), T.width W ^ 3 :=
        Finset.sum_nonneg fun T hT => by have := hwid T (Finset.mem_filter.1 hT).1; positivity
      have h3 : (0 : ℝ) ≤ max 16384 (2 * W.s ^ exS1.P.ζ) := le_max_of_le_left (by norm_num)
      positivity

/-- instance of `D8form` -/
theorem form_of (b : Bool) {Con} (H : D8form (exP 1 0 one_pos) (exC 0) pal2 Con) : ∃ (C₁ Cρ CB C : ℝ) (Q : Box) (w : Word) (EL : ℝ), 0 ≤ C₁ ∧ RawBox pal2 exS1.P exS1.P.h₀ Q (recB w b) {.x1lo} 0 ∧
    Con ((exC 0).kk 33792) 16384 C₁ Cρ CB C exS1 exS1.P.h₀ Q Q (recB w b) {.x1lo} 0 0 0 0 exS1.P.ζ EL 1 .open_ ∧
    (b = false → 1 ≤ Cρ → 0 ≤ CB → 0 ≤ C → Concl8 pal2 ((exC 0).kk 33792) 16384 C₁ Cρ CB C exS1 exS1.P.h₀ Q Q (recB w b) {.x1lo} 0 0 0 0 exS1.P.ζ EL 1 .open_) := by
  obtain ⟨cH, hcH, C₁, Cρ, h1, -, H⟩ := H
  obtain ⟨CB, C, L₀, H⟩ := H 33792 (by norm_num [KOk, exP, exC]) 16384 1 (by norm_num [exP])
  obtain ⟨Q, w, EL, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := ex_all b cH C₁ Cρ CB C L₀ hcH h1
  have h0 : (0 : ℝ) < exS1.P.h₀ := by norm_num [exS1, exP]
  exact ⟨C₁, Cρ, CB, C, Q, w, EL, h1, a11, H exS1 exS1_ok exS1.P.h₀ 1 Q Q (recR w b) (recB w b) {.x1lo} 0 0 0 0 exS1.P.ζ EL 1 .open_ h0 (by linarith) le_rfl one_le_two a1 le_rfl a2 a3 trivial
    ⟨_, Finset.mem_singleton_self _⟩ (Or.inl rfl) one_pos a4 a5 a6 a7 a8 a9 (fun T hT hf hb => absurd hb (a10 T hT hf)) a11 (by simp) hcH.le (by simp) (by simp), a12⟩

/-- **The hypotheses of the corrected Lemma D.8′ can be satisfied**, with a raw, a standard and two added actions at one site -/
theorem D8c_hyps_sat : ¬ D8form (exP 1 0 one_pos) (exC 0) pal2 fun _ _ _ _ _ _ _ _ _ _ lamW _ _ _ _ _ _ _ _ _ => ¬ (lamW.acts.length = 4 ∧ lamW.added.length = 2) := by
  intro H
  obtain ⟨C₁, Cρ, CB, C, Q, w, EL, -, -, h, -⟩ := form_of true H
  exact h (by simp [recB, pins, Record.added, ha0, ha1, pn0, pn1])
/-- **and hypotheses and conclusion hold together in one case**, whatever constants `≥ 0` (`C_ρ ≥ 1`) the lemma chooses -/
theorem D8c_concl_sat : ¬ D8form (exP 1 0 one_pos) (exC 0) pal2 fun c' rs C₁ Cρ CB C S h Q W lamW I v Ha T0 N0 ζ₀ EL Ttest ext =>
    1 ≤ Cρ ∧ 0 ≤ CB ∧ 0 ≤ C ∧ ¬ (lamW.acts.length = 2 ∧ Concl8 pal2 c' rs C₁ Cρ CB C S h Q W lamW I v Ha T0 N0 ζ₀ EL Ttest ext) := by
  intro H
  obtain ⟨C₁, Cρ, CB, C, Q, w, EL, -, -, ⟨h1, h2, h3, h⟩, h'⟩ := form_of false H
  exact h ⟨by simp [recB, pins], h' rfl h1 h2 h3⟩
end FH.X
#print axioms FH.X.D8form_eq
#print axioms FH.X.D8c_hyps_sat
#print axioms FH.X.D8c_concl_sat
