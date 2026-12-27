/-
FH.KG_D12: **Lemma D.12 (repeated block), (D10), PROVED** for potentials without a term of empty support: `D_12E` is `FH.D_12` with the one extra hypothesis `∀ h, S.Φ ∅ h = 0` (B.D5: "`X` is a finite connected set
of unit cells and contains everything `Φ_X` reads", supports nonempty; `FH.PotOk` omits it). `d12E : ∀ A G14 P₀ c, D_12E A G14 P₀ c`. Everything else is as in `FH.D_12`; the thresholds do not depend on `n1, n2, n3`.
Connected supports are NOT needed. `D_12Q` (with `Supp`, both clauses) and the encoded `D_12` under `∀ state, Φ_∅ = 0` (`d12_of`) are corollaries.
No axioms, no `sorry`.
-/
import FH.KG_Rec
import FH.KG_Phi
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.KG
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG
local notation "er" => ENNReal.ofReal
/-- `FH.D_12` for potentials without a term of empty support -/
def D_12E (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : Prop := ∀ CH κ : ℝ, 0 < κ → ∀ ε > 0, ∃ d₀ : ℝ, ∃ ε₁ > 0, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → (∀ h, S.Φ ∅ h = 0) → d₀ ≤ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → ∀ (n1 n2 n3 : ℕ) (h3 : 0 < n3), 0 < n1 → 0 < n2 →
  ∀ tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ, (∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) →
    lower ((n1 * n2 * n3 : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3)))
      (Zfree S 0 .open_ (blockBox m hs.pos r.y n1 n2 n3 h3) (r.block m n1 n2 n3 tt))
/-- `FH.D_12` for potentials with connected nonempty supports -/
def D_12Q (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : Prop := ∀ CH κ : ℝ, 0 < κ → ∀ ε > 0, ∃ d₀ : ℝ, ∃ ε₁ > 0, ∀ S D m a, (hs : Set10 A G14 P₀ c S D κ m a) → Supp S.Φ → d₀ ≤ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → ∀ (n1 n2 n3 : ℕ) (h3 : 0 < n3), 0 < n1 → 0 < n2 →
  ∀ tt : ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ, (∀ i1 i2 i3 b, tt i1 i2 i3 b ∈ r.times) →
    lower ((n1 * n2 * n3 : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * (a ^ 2 * (m : ℝ) ^ 3)))
      (Zfree S 0 .open_ (blockBox m hs.pos r.y n1 n2 n3 h3) (r.block m n1 n2 n3 tt))
/-- the encoded statement implies the corrected one -/
theorem d12E_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} (h : D_12 A G14 P₀ c) : D_12E A G14 P₀ c := fun CH κ hκ ε hε => by
  obtain ⟨d₀, ε₁, h1, h⟩ := h CH κ hκ ε hε
  exact ⟨d₀, ε₁, h1, fun S D m a hs _ => h S D m a hs⟩
theorem lower_exp {x : ℝ} {Z : ℝ≥0∞} (h : er (Real.exp x) ≤ Z) : lower x Z := by
  have p := Real.exp_pos x
  have z0 : Z ≠ 0 := fun h0 => by rw [h0] at h; exact absurd (ENNReal.ofReal_eq_zero.1 (le_zero_iff.1 h)) (not_le.2 p)
  unfold lower logZ; rw [if_neg z0]
  split_ifs with ht
  · exact le_top
  · rw [EReal.coe_le_coe_iff, Real.le_log_iff_exp_le (ENNReal.toReal_pos z0 ht)]
    exact (ENNReal.ofReal_le_iff_le_toReal ht).1 h
/-- the errors per copy are `o(T)` -/
theorem num {σ c κ ε : ℝ} (hσ : 0 < σ) (hc : 0 ≤ c) (hκ : 0 < κ) (hε : 0 < ε) : ∃ d₀ : ℝ, ∀ x : ℝ, d₀ ≤ x → 1 ≤ x →
    58 * x ^ 2 + x ^ (2 + 3 * σ) * (c + Real.log x) ≤ ε * (κ ^ 2 * x ^ (2 + 20 * σ)) := by
  set K := 58 + c + 1 / σ with hK
  have K0 : 0 < K := by positivity
  refine ⟨(K / (ε * κ ^ 2)) ^ (1 / (16 * σ)), fun x h1 h2 => ?_⟩
  have x0 : 0 < x := by linarith
  have e1 : x ^ 2 ≤ x ^ (2 + 4 * σ) := by
    rw [← Real.rpow_natCast x 2]; exact Real.rpow_le_rpow_of_exponent_le h2 (by push_cast; linarith)
  have e2 : x ^ (2 + 3 * σ) ≤ x ^ (2 + 4 * σ) := Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  have e3 : x ^ (2 + 3 * σ) * Real.log x ≤ 1 / σ * x ^ (2 + 4 * σ) := by
    have := Real.log_le_rpow_div x0.le hσ
    calc _ ≤ x ^ (2 + 3 * σ) * (x ^ σ / σ) := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg x0.le _)
      _ = 1 / σ * (x ^ (2 + 3 * σ) * x ^ σ) := by ring
      _ = _ := by rw [← Real.rpow_add x0]; congr 2; ring
  have e4 : K ≤ ε * κ ^ 2 * x ^ (16 * σ) := by
    have := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ 16 * σ by positivity)
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by positivity), Real.rpow_one, div_le_iff₀ (by positivity)] at this
    linarith
  have p : 0 < x ^ (2 + 4 * σ) := Real.rpow_pos_of_pos x0 _
  calc _ ≤ K * x ^ (2 + 4 * σ) := by rw [hK]; nlinarith [mul_le_mul_of_nonneg_left e2 hc]
    _ ≤ (ε * κ ^ 2 * x ^ (16 * σ)) * x ^ (2 + 4 * σ) := mul_le_mul_of_nonneg_right e4 p.le
    _ = ε * (κ ^ 2 * (x ^ (16 * σ) * x ^ (2 + 4 * σ))) := by ring
    _ = _ := by rw [← Real.rpow_add x0]; congr 3; ring
theorem cb_out {m : ℕ} {hm : 0 < m} {y : Site × ℝ} {i : Ix} {t : ℝ} (h : (cb m hm y i).t0 < t ∧ t < (cb m hm y i).t1) (n3 : ℕ) : t ∉ SS3 m y n3 := by
  rintro ⟨k, -, rfl⟩
  rw [cb_t1] at h; simp only [cb] at h
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have a1 : (i.2.2 : ℝ) < k := by by_contra h'; push_neg at h'; nlinarith [h.1]
  have a2 : (k : ℝ) < i.2.2 + 1 := by by_contra h'; push_neg at h'; nlinarith [h.2]
  have a1 : i.2.2 < k := by exact_mod_cast a1
  have a2 : k < i.2.2 + 1 := by exact_mod_cast a2
  omega
theorem bd_cell {Q : Box} {m : ℕ} (hm : 0 < m) (h1 : Q.L1 = m) (h2 : Q.L2 = m) (h3 : Q.len = m) : ((bdC Q).card : ℝ) ≤ 18 * (m : ℝ) ^ 2 := by
  refine (bdC_card (by rw [h3]; exact_mod_cast hm)).trans (le_of_eq ?_)
  unfold FH.B.bArea; rw [h1, h2, h3]; ring
/-- the lengths of the windows of all crossings -/
theorem win_prod {m : ℕ} {hm : 0 < m} {r : CellRec} (G : Geo m hm r) (n1 n2 n3 : ℕ) {τ E : ℝ} (hτ : 0 < τ) (hE : ∑ i, Real.log (1 / (r.ev i).len) ≤ E) :
    er (Real.exp (-((n1 * n2 * n3 : ℕ) * (E + r.n * (|Real.log (τ / 4)| + Real.log m))))) ≤ ∏ e ∈ EE r n1 n2 n3, er (τ / 2) * volume (KE m r e) := by
  classical
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have l0 : ∀ j, 0 < (r.ev j).len := fun j => (G.geo j).2.2.2.2.2.2.1
  have lm : ∀ j, Real.log (r.ev j).len ≤ Real.log m := fun j => by
    obtain ⟨-, -, -, -, -, -, h7, h8, h9⟩ := G.geo j
    simp only [cutBox, Box.t1] at h8 h9
    exact Real.log_le_log h7 (by linarith)
  have e1 : ∀ e : Kx r, er (τ / 2) * volume (KE m r e) = er (Real.exp (Real.log (τ / 4) + Real.log (r.ev e.2).len)) := fun e => by
    rw [KE_vol G, ← ENNReal.ofReal_mul (by positivity), Real.exp_add, Real.exp_log (by positivity), Real.exp_log (l0 _)]; congr 1; ring
  rw [Finset.prod_congr rfl fun e _ => e1 e, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le, ← Real.exp_sum]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  let g : Fin r.n → ℝ := fun j => -|Real.log (τ / 4)| + Real.log (r.ev j).len - Real.log m
  have g0 : ∀ j, g j ≤ 0 := fun j => by have := lm j; have := abs_nonneg (Real.log (τ / 4)); simp only [g]; linarith
  have g1 : ∑ e ∈ EE r n1 n2 n3, g e.2 ≤ ∑ e ∈ EE r n1 n2 n3, (Real.log (τ / 4) + Real.log (r.ev e.2).len) := Finset.sum_le_sum fun e _ => by
    have := neg_abs_le (Real.log (τ / 4)); have := Real.log_nonneg m1; simp only [g]; linarith
  have g2 : ∑ e ∈ II n1 n2 n3 ×ˢ (Finset.univ : Finset (Fin r.n)), g e.2 ≤ ∑ e ∈ EE r n1 n2 n3, g e.2 := by
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e : Kx r => -g e.2) (show EE r n1 n2 n3 ⊆ II n1 n2 n3 ×ˢ Finset.univ from Finset.filter_subset _ _) fun e _ _ => by have := g0 e.2; linarith
    rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib] at this; linarith
  have g3 : ∑ e ∈ II n1 n2 n3 ×ˢ (Finset.univ : Finset (Fin r.n)), g e.2 = (n1 * n2 * n3 : ℕ) * ∑ j, g j := by
    rw [Finset.sum_product]; simp only [Finset.sum_const, nsmul_eq_mul]
    congr 2; unfold II; simp [mul_assoc]
  have g4 : -(E + r.n * (|Real.log (τ / 4)| + Real.log m)) ≤ ∑ j, g j := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [one_div, Real.log_inv, Finset.sum_neg_distrib] at hE
    linarith
  have := mul_le_mul_of_nonneg_left g4 (Nat.cast_nonneg (α := ℝ) (n1 * n2 * n3))
  rw [mul_neg] at this
  linarith
/-- **Lemma D.12** -/
theorem d12E (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : D_12E A G14 P₀ c := by
  intro CH κ hκ ε hε
  by_cases hσ : 0 < P₀.σ
  swap; · exact ⟨0, 1, one_pos, fun S D m a hs => absurd (hs.ok.same.σ ▸ hs.ok.exp.σpos) hσ⟩
  obtain ⟨d₀, hd⟩ := num hσ (abs_nonneg (Real.log (P₀.τ / 4))) hκ (half_pos hε)
  refine ⟨d₀, ε / 4, by positivity, fun S D m a hs hE hm v r hr n1 n2 n3 h3 h1 h2 tt htt => ?_⟩
  have hP := hs.ok.pot
  have G := geo_of hr
  have hpos := hs.pos
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
  have m0 : (0 : ℝ) < m := by linarith
  obtain ⟨k, hk⟩ := hs.dvd
  have k0 : 0 < k := by rcases Nat.eq_zero_or_pos k with h | h; · rw [h] at hk; omega
                        · exact h
  have hm2 : 2 ≤ m := by rw [hk]; unfold b₀; omega
  have hev : Even m := by rw [hk]; exact ((by decide : Even b₀)).mul_right k
  have eτ : S.P.τ = P₀.τ := hs.ok.same.τ
  have eσ : S.P.σ = P₀.σ := hs.ok.same.σ
  have e0 := hs.ok.eps
  have e1 := hP.small
  set T := a ^ 2 * (m : ℝ) ^ 3 with hT
  have hTl : κ ^ 2 * (m : ℝ) ^ (2 + 20 * P₀.σ) ≤ T := by
    have h := hs.amp.1
    have p : 0 ≤ κ * (m : ℝ) ^ (-(γp S.P)) := by positivity
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p h 2) (show (0 : ℝ) ≤ (m : ℝ) ^ 3 by positivity)
    refine le_trans (le_of_eq ?_) this
    rw [mul_pow, mul_assoc]; congr 1
    rw [← Real.rpow_natCast (_ ^ _) 2, ← Real.rpow_mul m0.le, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add m0]
    congr 1; unfold γp; rw [eσ]; push_cast; ring
  -- the number of cut events
  have tm : (fun j => (r.ev j).lo + (r.ev j).len / 2) ∈ r.times := fun j => by
    have := (G.geo j).2.2.2.2.2.2.1
    constructor <;> dsimp only <;> linarith
  have hn : (r.n : ℝ) ≤ (m : ℝ) ^ (2 + 3 * P₀.σ) := by
    have := (hr.bounds _ tm _ tm).cnt
    rw [eσ] at this
    refine le_trans ?_ this
    have e : (r.data (fun j => (r.ev j).lo + (r.ev j).len / 2) fun j => (r.ev j).lo + (r.ev j).len / 2).acts.length = r.n + r.n := by simp [CellRec.data]
    rw [e]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) r.n]
  -- one copy
  set x : ℝ := S.P.p * (m : ℝ) ^ 3 - (CH + ε / 4) * T - 18 * (m : ℝ) ^ 2 * S.P.ε₀ with hx
  have cell : ∀ t ∈ r.times, ∀ t' ∈ r.times, lower x (Zfree S 0 .open_ (cutBox m hpos r.y) (r.data t t')) := fun t ht t' ht' => by
    refine lower_exp ((le_trans ?_ (mul_le_mul_left' (of_lower (hr.d9 t ht t' ht')) _)).trans (zfree_del hP _ _ _))
    rw [er_exp]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := mul_le_mul_of_nonneg_right (bd_cell (Q := cutBox m hpos r.y) hpos rfl rfl rfl) e0
    rw [hx]; linarith
  have hw : (r.block m n1 n2 n3 tt).whi = (r.block m n1 n2 n3 tt).wlo := rfl
  have L := lay (hm := hpos) (n3 := n3) (h3 := h3) ⟨h1, h2⟩ r.y
  have hU : ∀ b ∈ (r.block m n1 n2 n3 tt).acts, b.u.x ∈ (blockBox m hpos r.y n1 n2 n3 h3).sites ∧ (blockBox m hpos r.y n1 n2 n3 h3).t0 < b.t ∧ b.t < (blockBox m hpos r.y n1 n2 n3 h3).t1 ∧ b.t ∉ SS3 m r.y n3 := fun b hb => by
    obtain ⟨i, hi, hin⟩ := block_in G htt hb
    obtain ⟨s1, s2, s3⟩ := L.D.sub i hi
    exact ⟨s1 hin.1, s2.trans_lt hin.2.1, hin.2.2.trans_le s3, cb_out hin.2 n3⟩
  have key := glue_all L hP hs.ok.meas (cutb_noe L.D hP hE hpos fun i _ => ⟨rfl, rfl, rfl⟩) (e := .open_) hw hU trivial (E := EE r n1 n2 n3) (f := fE m r) (Kt := KE m r) KE_meas (fun e he => fE_ok G e ⟨h1, h2⟩ he)
    (fun e he t ht => by
      have := KE_t G ht
      obtain ⟨-, s2, s3⟩ := L.D.sub e.1 (mem_EE.1 he).1
      exact ⟨s2.trans_lt this.1, this.2.trans_le s3, KE_out G ht n3, KE_cr G ht⟩)
    (fun e _ e' _ t => KE_dj G) (A := S.P.τ / 2) (by have := S.P.hτ; linarith)
    (fun e _ t => by unfold ampL fE; simp [amplitude, mvE, z3])
    (fun _ => x) (fun Lc sL gd i hi => by
      obtain ⟨t, ht, t', ht', h⟩ := rec_id G hm2 hev htt sL gd hi
      rw [h S hP]; exact cell t ht t' ht')
  refine lower_exp (le_trans ?_ key)
  have wp := win_prod G n1 n2 n3 S.P.hτ hr.short
  refine le_trans ?_ (mul_le_mul_left' wp _)
  rw [er_exp, er_exp]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have cI : (II n1 n2 n3).card = n1 * n2 * n3 := by unfold II; simp [mul_assoc]
  set N : ℝ := ((n1 * n2 * n3 : ℕ) : ℝ) with hN
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  rw [Finset.sum_const, cI, nsmul_eq_mul, ← hN]
  have l0 := Real.log_nonneg m1
  have b3 := hd m hm m1
  have b4 : (r.n : ℝ) * (|Real.log (S.P.τ / 4)| + Real.log m) ≤ (m : ℝ) ^ (2 + 3 * P₀.σ) * (|Real.log (P₀.τ / 4)| + Real.log m) := by
    rw [eτ]; exact mul_le_mul_of_nonneg_right hn (by positivity)
  have b5 : (m : ℝ) ^ 2 * S.P.ε₀ ≤ (m : ℝ) ^ 2 := mul_le_of_le_one_right (by positivity) e1
  have b6 := mul_le_mul_of_nonneg_left hTl (half_pos hε).le
  have fin : S.P.p * (m : ℝ) ^ 3 - (CH + ε) * T ≤ -(40 * ((m : ℝ) ^ 2 * S.P.ε₀)) + x + -(ε / 4 * T + r.n * (|Real.log (S.P.τ / 4)| + Real.log m)) := by
    rw [hx]; linarith
  have := mul_le_mul_of_nonneg_left fin N0
  linarith
/-- with both clauses of B.D5 that `PotOk` omits -/
theorem d12Q (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) : D_12Q A G14 P₀ c := fun CH κ hκ ε hε => by
  obtain ⟨d₀, ε₁, h1, h⟩ := d12E A G14 P₀ c CH κ hκ ε hε
  exact ⟨d₀, ε₁, h1, fun S D m a hs hE => h S D m a hs hE.1⟩
/-- **the encoded statement** `FH.D_12`, if no admitted state has a term of empty support -/
theorem d12_of {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} (hE : ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → ∀ h, S.Φ ∅ h = 0) : D_12 A G14 P₀ c := fun CH κ hκ ε hε => by
  obtain ⟨d₀, ε₁, h1, h⟩ := d12E A G14 P₀ c CH κ hκ ε hε
  exact ⟨d₀, ε₁, h1, fun S D m a hs => h S D m a hs (hE S D κ m a hs)⟩
/-- the field `d12` (`K14.d12`, `Asm14R.d12`), same type, if no admitted state has a term of empty support -/
theorem d12_field {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} (hE : ∀ k, KOk P₀ c k → ∀ S D κ m a, Set10 A G14 P₀ (c.kk k) S D κ m a → ∀ h, S.Φ ∅ h = 0) :
    ∀ k, KOk P₀ c k → D_12 A G14 P₀ (c.kk k) := fun k hk => d12_of (hE k hk)
end FH.KG
#print axioms FH.KG.d12E
#print axioms FH.KG.d12Q
#print axioms FH.KG.d12_of
#print axioms FH.KG.d12_field
