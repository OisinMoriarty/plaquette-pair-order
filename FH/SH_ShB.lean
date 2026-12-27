/-
FH.SH_ShB: **Operation B, (D13)**, with the shell statement freed of kernels. `ShellDat` contains only boxes, records and slots: the division of the box into the block and the shell cells, the crossing events, the set of slots with its volume, the ports.
PROVED here: `OpB_S`: Operation B from `ShellDat` and the repaired Lemma D.8′ (`D8atO`); Lemma D.12 (`FH.KG.d12Q`) and the gluing (`FH.QF.glue_w`) are used as proved theorems.
Corrections against `FH.X.Core_shellB`: `Supp Φ`; palette room; the loss. The outer crossings of the block are integrated over their windows with the weight `τ/2` each; this costs `∑ log(1/len) ≤ ε₁ a² m³` (`CellRecOk.short`), `O(1)` for each of the at most `C m^{2+3σ}`
crossings, and the choice of one time order; `Core_shellB` allowed `E_g m² (1+log m)²` only. No axioms, no `sorry`.
-/
import FH.SH_RStatement
import FH.QF_Mk2
import FH.KG_D12
import FH.X_OpB
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.KG
local notation "er" => ENNReal.ofReal
variable {A : PriorPreds} {G14 : State → ℕ → Prop} {P₀ : Params} {c : DConst} {Pal : Palette}
/-- the block of D.12 at its place inside `Q` -/
def blk (Q : Box) (m n : ℕ) (hm : 0 < m) (h3 : 0 < n) (y : Site × ℝ) : Box := { blockBox m hm y n n n h3 with x1 := Q.x1 + m, x2 := Q.x2 + m, t0 := Q.t0 + m }
/-- two records that agree on the sites of `V` -/
structure SameOn (V : Box) (l l' : Record) : Prop where
  lo : ∀ x ∈ V.sites, l.wlo x = l'.wlo x
  hi : ∀ x ∈ V.sites, l.whi x = l'.whi x
  i1 : ∀ a ∈ l.acts, a.u.x ∈ V.sites
  i2 : ∀ a ∈ l'.acts, a.u.x ∈ V.sites
  al : ∀ x ∈ V.sites, ∀ t, alx x (fib t l.timed) = alx x (fib t l'.timed)
/-- the loss of the gluing -/
def lossB (σ Eg ε T : ℝ) (m : ℕ) : ℝ := Eg * ((m : ℝ) ^ 2 * (1 + Real.log m) ^ 2 + (m : ℝ) ^ (2 + 4 * σ) + ε * T)
/-- boxes of the division: `none` is the block -/
def Bo (BB : Box) {N : ℕ} (W : Fin N → Box) : Option (Fin N) → Box := fun o => o.elim BB W
/-- record of a box of the division for the slots `s` -/
def ro (V : Box) (lam : Record) (W₀ : ℝ → Word) {M : ℕ} (e1 : Fin M → FreeEvent) (s : Fin M → ℝ) : Record := recP V lam (lst s e1) (W₀ V.t0) (W₀ V.t1)
/-- **the shell of Operation B without kernels** -/
def ShellDat (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ CH Mv : ℝ, ∃ C₅ : ℝ, 0 ≤ C₅ ∧ ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ K : ℕ, ∃ Eg Csep d₀ : ℝ, 0 ≤ Eg ∧ ∃ ε₁ > 0, ∃ ω > 0, ∀ ε₂ > 0, ε₂ ≤ ε₁ →
  ∀ k, 2 ≤ k → k ≤ K → ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → Supp S.Φ → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₂ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record), FH.X.CutConv Q → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
    Q.len = 2 ^ k * m → Q.s = 2 ^ k * m → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1 → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2 →
    (∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) → PortsB Pal S.P a ω k v Q lam →
  ∃ (h3 : 0 < 2 ^ k - 2) (N M : ℕ) (W Rt : Fin N → Box) (e1 : Fin M → FreeEvent) (Sl : Set (Fin M → ℝ)) (T₀ : Set ℝ) (lev : Option (Fin N) → ℕ) (W₀ : ℝ → Word)
    (tt : (Fin M → ℝ) → ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) (rt : Fin N → (Fin M → ℝ) → Record) (I : Fin N → Finset Face) (u : Fin N → Face → ℝ),
    N ≤ 6 * (2 ^ k) ^ 2 ∧ Lay Finset.univ (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W) Q T₀ lev ∧ (∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x) ∧ (∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x) ∧
    (∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀) ∧ (∀ i, (e1 i).ok Q.sites ∧ (e1 i).isPin = false) ∧ MeasurableSet Sl ∧
    (∀ s ∈ Sl, StrictMono s ∧ ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ∉ T₀ ∧ Cr Finset.univ (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W) (s i) (e1 i)) ∧
    er (Real.exp (-lossB S.P.σ Eg ε₂ (a ^ 2 * (m : ℝ) ^ 3) m)) ≤ er ((S.P.τ / 2) ^ M) * volume Sl ∧
    (∀ s ∈ Sl, (∀ i1 i2 i3 b, tt s i1 i2 i3 b ∈ r.times) ∧
      SameOn (blk Q m (2 ^ k - 2) hs.pos h3 r.y) (ro (blk Q m (2 ^ k - 2) hs.pos h3 r.y) lam W₀ e1 s)
        (shR (Q.x1 + m - r.y.1.1, Q.x2 + m - r.y.1.2) ⌊Q.t0 + m - r.y.2⌋ (r.block m (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) (tt s)))) ∧
    ∀ i, Near (c.kk k₀') (W i) ∧ (W i).s = m ∧ (∀ f ∉ I i, |u i f| ≤ C₅ * a) ∧
      ((I i = ∅ ∧ ∀ s ∈ Sl, Regular Pal S.P (W i) (ro (W i) lam W₀ e1 s) (u i)) ∨
       ((I i).Nonempty ∧ (Rt i).s = m ∧ ∀ s ∈ Sl, (∀ b ∈ (rt i s).acts, b.kind = .half) ∧
          RootTests S.P 1 (1 * S.P.C₀) (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)) (a ^ 2 * (m : ℝ) ^ 3) (Rt i) (rt i s) ∧ CondQ S.P (Rt i) (rt i s) ∧
          RawFrom S.P.B (Rt i) (rt i s) (W i) (ro (W i) lam W₀ e1 s) (I i) ∧ (ro (W i) lam W₀ e1 s).added = [] ∧
            FH.X.SepC Pal S.P Csep (Rt i) (rt i s) (W i) (ro (W i) lam W₀ e1 s) (I i) ∧
            RawBox Pal S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) (u i) ∧
            (∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → Bad S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) T → T.width (W i) ≤ (m : ℝ) ^ (1 - 14 * S.P.σ)) ∧
            rawSum S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3) ∧
            badVol S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) ≤ (m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)))
/-- Operation B, (D13), with `Supp Φ` -/
def OpBS (A : PriorPreds) (G14 : State → ℕ → Prop) (P₀ : Params) (c : DConst) (Pal : Palette) : Prop := ∀ CH Mv : ℝ, ∃ CB > 0, ∀ k₀' : ℝ, KOk P₀ c k₀' → ∀ κ > 0, ∀ ε > 0, ∀ K : ℕ,
  ∃ d₀ : ℝ, ∃ ε₁ > 0, ∃ ω > 0, ∀ k, 2 ≤ k → k ≤ K →
  ∀ S D m a, (hs : Set10 A G14 P₀ (c.kk k₀') S D κ m a) → Supp S.Φ → d₀ ≤ m → ∀ qP : ℕ, CPis c qP → (b₀ * qP) ∣ m →
  ∀ (v : V3_D) (r : CellRec), CellRecOk S CH a ε₁ m hs.pos v r → (∀ f : Face, |f.dot v| ≤ Mv) →
  ∀ (Q : Box) (lam : Record) (L : ℝ) (ext : Ext), FH.X.CutConv Q → ext.ok Q lam → Q.OnLattice → Q.L1 = 2 ^ k * m → Q.L2 = 2 ^ k * m →
    Q.len = 2 ^ k * m → Q.s = 2 ^ k * m → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1 → ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2 →
    (∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) → PortsB Pal S.P a ω k v Q lam → 1 ≤ L → DR.RatioBelowv (c.kk k₀') Pal S L Q.s →
    lower (S.P.p * Q.vol - errB S.P CB L a ε (2 ^ k) m) (Zfree S 0 ext Q lam)
/-- the kernel of the block at its place -/
theorem blk_low {S : State} (hP : PotOk S.P S.Φ) {Q : Box} {m n : ℕ} (hm : 0 < m) (h3 : 0 < n) {r : CellRec} {qP : ℕ} (hq : CPis c qP) (hd : (b₀ * qP) ∣ m) (h1 : ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1) (h2 : ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2)
    (ht : ∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP) {l l' : Record} (hl : SameOn (blk Q m n hm h3 r.y) l (shR (Q.x1 + m - r.y.1.1, Q.x2 + m - r.y.1.2) ⌊Q.t0 + m - r.y.2⌋ l')) :
    Zfree S 0 .open_ (blk Q m n hm h3 r.y) l = Zfree S 0 .open_ (blockBox m hm r.y n n n h3) l' := by
  rw [zfree_congr hP _ hl.lo hl.hi hl.i1 hl.i2 hl.al]
  have h2b : (2 : ℤ) ∣ ((b₀ * qP : ℕ) : ℤ) := by push_cast; exact Dvd.dvd.mul_right (by norm_num [b₀]) _
  have hmz : (2 : ℤ) ∣ (m : ℤ) := h2b.trans (by exact_mod_cast hd)
  obtain ⟨i, hi⟩ := ht
  have hc := hq.2
  have hfl : ((⌊Q.t0 + m - r.y.2⌋ : ℤ) : ℝ) = Q.t0 + m - r.y.2 := by
    have : Q.t0 + m - r.y.2 = ((i * (b₀ * qP) + m : ℤ) : ℝ) := by rw [hi, hc]; push_cast; ring
    rw [this, Int.floor_intCast]
  have tr : Tr (Q.x1 + m - r.y.1.1, Q.x2 + m - r.y.1.2) ⌊Q.t0 + m - r.y.2⌋ (blockBox m hm r.y n n n h3) (blk Q m n hm h3 r.y) := by
    refine ⟨?_, ?_, rfl, rfl, ?_, rfl⟩
    · show Q.x1 + m = r.y.1.1 + _; ring
    · show Q.x2 + m = r.y.1.2 + _; ring
    · show Q.t0 + m = r.y.2 + _; rw [hfl]; ring
  refine zfree_shift hP (even_iff_two_dvd.2 ?_) (even_iff_two_dvd.2 ?_) tr l'
  · have := dvd_add (h2b.trans h1) hmz; convert this using 1; ring
  · have := dvd_add (h2b.trans h2) hmz; convert this using 1; ring
/-- the loss is small against `T` -/
theorem loss_small {σ κ : ℝ} (hσ : 0 < σ) (hσ1 : 40 * σ ≤ 1) (hκ : 0 < κ) {Eg η : ℝ} (hE : 0 ≤ Eg) (hη : 0 < η) :
    ∃ d₀ : ℝ, 1 ≤ d₀ ∧ ∀ (m : ℕ) (T : ℝ), d₀ ≤ m → κ ^ 2 * (m : ℝ) ^ (2 + 20 * σ) ≤ T → ∀ ε, 0 < ε → Eg * ε ≤ η / 3 → lossB σ Eg ε T m ≤ η * T := by
  obtain ⟨d₁, h1, h2⟩ := errB_small hσ hσ1 hκ 0 Eg 0 le_rfl hE le_rfl (show 0 < η / 3 by positivity)
  have h3 : Tendsto (fun d : ℝ => Eg * (κ⁻¹ ^ 2 * d ^ (-(16 * σ)))) atTop (𝓝 0) := by
    have := ((tendsto_rpow_neg_atTop (show 0 < 16 * σ by linarith)).const_mul (κ⁻¹ ^ 2)).const_mul Eg
    simpa using this
  obtain ⟨d₂, h4⟩ := eventually_atTop.1 (h3.eventually_le_const (show 0 < η / 3 by positivity))
  refine ⟨max d₁ d₂, h1.trans (le_max_left _ _), fun m T hm hT ε hε he => ?_⟩
  have m0 : (0 : ℝ) < m := by linarith [(le_max_left _ _).trans hm]
  have hT0 : 0 ≤ T := le_trans (by positivity) hT
  have a1 := h2 m T ((le_max_left _ _).trans hm) hT
  rw [zero_mul, zero_add] at a1
  have a2 := mul_le_mul_of_nonneg_right (h4 m ((le_max_right _ _).trans hm)) hT0
  have a3 := mul_le_mul_of_nonneg_right he hT0
  have a4 : (m : ℝ) ^ (2 + 4 * σ) ≤ κ⁻¹ ^ 2 * (m : ℝ) ^ (-(16 * σ)) * T := by
    calc (m : ℝ) ^ (2 + 4 * σ) = κ⁻¹ ^ 2 * (m : ℝ) ^ (-(16 * σ)) * (κ ^ 2 * (m : ℝ) ^ (2 + 20 * σ)) := by
          have : (m : ℝ) ^ (2 + 4 * σ) = (m : ℝ) ^ (-(16 * σ)) * (m : ℝ) ^ (2 + 20 * σ) := by rw [← Real.rpow_add m0]; congr 1; ring
          rw [this]; field_simp
      _ ≤ _ := by gcongr
  have a5 := mul_le_mul_of_nonneg_left a4 hE
  unfold lossB; linarith
set_option maxHeartbeats 8000000 in
/-- **Operation B** from the one-cell bound and the shell without kernels -/
theorem OpB_raw {O : Params → Box → Record → Prop} (hO : ∀ P Q l, (∀ b ∈ l.acts, b.kind = .half) → O P Q l) {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (h8 : ∀ k₀', KOk P₀ c k₀' → RawBound (fun S => Supp S.Φ) O P₀ (c.kk k₀') Pal cH C₁ Cρ) (hcore : ShellDat A G14 P₀ c Pal) :
    OpBS A G14 P₀ c Pal := by
  classical
  intro CH₀ Mv
  obtain ⟨C₅, hC₅, hcore⟩ := hcore CH₀ Mv
  set CH := max CH₀ 0 with hCH
  have hCH0 : 0 ≤ CH := le_max_right _ _
  have hCH1 : CH₀ ≤ CH := le_max_left _ _
  set Ct := |C₁| + |Cρ| with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  refine ⟨CH + 6 * (Ct + 1) * (2 * C₅ ^ 2 + CH + 2), by positivity, fun k₀' hk κ hκ ε hε K => ?_⟩
  -- without a state there is nothing to prove
  by_cases hex : ∃ S, SOk P₀ (c.kk k₀') S
  swap
  · exact ⟨0, 1, one_pos, 1, one_pos, fun k _ _ S D m a hs => absurd ⟨S, hs.ok⟩ hex⟩
  obtain ⟨S₀, hS₀⟩ := hex
  have hσ : 0 < P₀.σ := by rw [← hS₀.same.σ]; exact hS₀.exp.σpos
  have hσ1 : 40 * P₀.σ ≤ 1 := by
    rw [← hS₀.same.σ]; linarith [hS₀.exp.s1, hS₀.exp.θγ, hS₀.exp.θpos, hS₀.exp.σpos]
  obtain ⟨Eg, Csep, d₁, hEg, ε₁, hε₁, ω, hω, hcore⟩ := hcore k₀' hk κ hκ K
  obtain ⟨d₂, ε₃, hε₃, h12⟩ := d12Q A G14 P₀ (c.kk k₀') CH₀ κ hκ ε hε
  set rs : ℝ := 2 * P₀.B with hrs
  obtain ⟨K', L₀, hK', hraw⟩ := h8 k₀' hk rs Csep le_rfl
  obtain ⟨d₃, hd₃, hsm1⟩ := errB_small hσ hσ1 hκ K' 0 rs hK' le_rfl (by positivity) (show 0 < ε / 7 by positivity)
  set Eg' := Eg + 900 * 4 ^ K with hEg'
  have hEg'0 : 0 ≤ Eg' := by positivity
  obtain ⟨d₄, hd₄, hsm2⟩ := loss_small hσ hσ1 hκ hEg'0 (show 0 < ε / 7 by positivity)
  obtain ⟨d₆, -, hd₆⟩ := FH.X.pow_small (show 1 - 14 * P₀.σ < 1 by linarith) 3
  -- anchors
  set hb : ℝ := min cH (c.hstar / (2 * max c.Cra 1)) with hhb
  have hm1 : 0 < max c.Cra 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hhst : 0 < c.hstar := hS₀.d1.hspos
  have hhb0 : 0 < hb := lt_min hcH (by positivity)
  have hhb1 : hb ≤ c.hstar := (min_le_right _ _).trans (div_le_self hhst.le (by linarith [le_max_right c.Cra 1]))
  obtain ⟨d₅, hd₅⟩ : ∃ d₅ : ℝ, ∀ d ≥ d₅, C₅ * (κ⁻¹ * d ^ (-((1 - 20 * P₀.σ) / 2))) ≤ hb := by
    have : Tendsto (fun d : ℝ => C₅ * (κ⁻¹ * d ^ (-((1 - 20 * P₀.σ) / 2)))) atTop (𝓝 (C₅ * (κ⁻¹ * 0))) :=
      ((tendsto_rpow_neg_atTop (by linarith)).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at this
    exact eventually_atTop.1 (this.eventually_le_const hhb0)
  set ε₂ := min (min ε₁ ε₃) (ε / 7 / 3 / (Eg' + 1)) with hε₂
  have hε₂0 : 0 < ε₂ := by positivity
  have hε₂E : Eg' * ε₂ ≤ ε / 7 / 3 := by
    have h1 : ε₂ * (Eg' + 1) ≤ ε / 7 / 3 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    linarith
  refine ⟨max d₁ (max d₂ (max d₃ (max d₄ (max d₅ (max L₀ (max (rs + 1) (max d₆ 8192))))))), ε₂, hε₂0, ω, hω, ?_⟩
  intro k hk2 hkK S D m a hs hsup hdm qP hcP hdvd v r hr hv Q lam L ext hcv hext hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports hL hrat
  simp only [max_le_iff] at hdm
  obtain ⟨m1, m2, m3, m4, m5, m6, m7', m8, m9⟩ := hdm
  have m7 : rs ≤ m := by linarith
  obtain ⟨h3, N, M, W, Rt, e1, Sl, T₀, lev, W₀, tt, rt, I, u, hN, hLay, hw0, hw1, hU, he1, hSm, hSl, hvS, hblk, hcell⟩ := hcore ε₂ hε₂0 ((min_le_left _ _).trans (min_le_left _ _)) k hk2 hkK S D m a hs hsup m1 qP hcP hdvd v r
    hr hv Q lam hcv hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hports
  have hok := hs.ok
  have hsame := hok.same
  have eσ : S.P.σ = P₀.σ := hsame.σ
  rw [← eσ] at hsm1 hsm2 hσ hσ1 hd₅ hd₆
  have hmR : (1 : ℝ) ≤ m := hd₃.trans m3
  have hm0 : (0 : ℝ) < m := by linarith
  set T := a ^ 2 * (m : ℝ) ^ 3 with hT
  set X := (m : ℝ) ^ (2 + 20 * S.P.σ) with hX
  have ha1 := hs.amp.1
  have ha2 := hs.amp.2
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  have hT0 : 0 ≤ T := by positivity
  have hX0 : 0 ≤ X := by positivity
  have hTX : κ ^ 2 * (m : ℝ) ^ (2 + 20 * S.P.σ) ≤ T := by
    have e : (m : ℝ) ^ (2 + 20 * S.P.σ) = ((m : ℝ) ^ (-(γp S.P))) ^ 2 * (m : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast ((m : ℝ) ^ (-(γp S.P))) 2, ← Real.rpow_mul hm0.le, ← Real.rpow_natCast (m : ℝ) 3, ← Real.rpow_add hm0]
      congr 1; unfold γp; push_cast; ring
    rw [e, hT, ← mul_assoc, ← mul_pow]; gcongr
  have hJ : C₅ * a ≤ hb := by
    refine le_trans ?_ (hd₅ m m5)
    unfold γp at ha2; gcongr
  have hJ0 : 0 ≤ C₅ * a := by positivity
  have hsmall1 := hsm1 m T m3 hTX
  have hsmall2 := hsm2 m T m4 hTX ε₂ hε₂0 hε₂E
  rw [zero_mul, add_zero] at hsmall1
  have hB : (S.P.B : ℝ) ≤ m := by
    rw [hsame.B]; have : (0 : ℝ) ≤ P₀.B := by positivity
    linarith
  have hn4 : (4 : ℝ) ≤ 2 ^ k := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hk2
  have hmQ : (m : ℝ) < Q.s := by rw [hQs]; nlinarith
  have hsq : (m : ℝ) ^ 2 ≤ X := by
    rw [hX, ← Real.rpow_natCast (m : ℝ) 2]
    exact Real.rpow_le_rpow_of_exponent_le hmR (by push_cast; linarith)
  set Z := (Ct + 1) * (2 * C₅ ^ 2 + CH + 2) with hZ
  -- costs of the shell cells
  have hx : ∀ t ∈ Sl, ∀ i e, Ext.ok (W i) (ro (W i) lam W₀ e1 t) e →
      lower (S.P.p * (W i).vol - (L * (Z * (T + X)) + ε / 7 * T)) (Zfree S 0 e (W i) (ro (W i) lam W₀ e1 t)) := by
    intro t ht i e he
    obtain ⟨w1, w2, w3, w4⟩ := hcell i
    rcases w4 with ⟨hI, hreg⟩ | ⟨hI, r1, r4⟩
    · have h := hrat (W i) (ro (W i) lam W₀ e1 t) (u i) (C₅ * a) e w1 (by rw [w2]; exact hB) (by rw [w2]; exact hmQ) he (hreg t ht)
        (fun f => w3 f (by rw [hI]; simp)) (hJ.trans hhb1)
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff]
      have e1 : Wc S.P (W i).s (C₅ * a) = C₅ ^ 2 * T + X := by unfold Wc; rw [w2, hT, hX]; ring
      rw [e1]
      have : C₅ ^ 2 * T + X ≤ Z * (T + X) := by
        have z1 : C₅ ^ 2 + 1 ≤ Z := by
          rw [hZ]; nlinarith [mul_nonneg hCt0 (show 0 ≤ 2 * C₅ ^ 2 + CH + 2 by positivity), sq_nonneg C₅]
        calc _ ≤ (C₅ ^ 2 + 1) * (T + X) := by nlinarith [mul_nonneg (sq_nonneg C₅) hX0]
          _ ≤ _ := by gcongr
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ L by linarith)
      have : 0 ≤ ε / 7 * T := by positivity
      linarith
    · obtain ⟨q0, r2, r3, q1, q2, q3, q4, q5, q6, q7⟩ := r4 t ht
      have hTp : 0 < T := by positivity
      have h := hraw S L (by linarith) hok.toMOk hsup S.P.h₀ 1 (Rt i) (W i) (rt i t) (ro (W i) lam W₀ e1 t) (I i) (u i) (C₅ * a) (C₅ * a) (C₅ * a)
        (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * T) T e hok.d1.h0pos (by linarith [hok.d1.h0pos]) le_rfl (by norm_num)
        (by rw [r1]; exact m6) (by rw [w2, r1])
        (fun Q' lam' v' J' e' b1 b2 b3 b4 b5 b6 b7 => hrat Q' lam' v' J' e' b1 b2 (by rw [w2] at b3; linarith) b4 b5 b6 b7)
        w1 (by rw [w2]; exact m7) he hI (Or.inr rfl) hTp (by positivity) (hO _ _ _ q0) r2 q1 r3
        (by rw [q2]; intro a ha; simp at ha) ⟨by rw [w2]; linarith, by rw [r1, w2]; exact hd₆ m m8, q3⟩ (by rw [r1]; exact q5) q4 w3 hJ0 hJ
        (fun f hf _ => w3 f hf) (fun f hf _ => w3 f hf)
      refine le_trans ?_ h
      rw [EReal.coe_le_coe_iff, r1, w2]
      have z2 : K' * ((m : ℝ) ^ (4 * S.P.σ) * ((1 + (m : ℝ) ^ (2 * S.P.σ)) * ((m : ℝ) ^ 2 + badVol S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 t) (I i)) +
            (m : ℝ) ^ (-(9 * S.P.σ)) * T) + (max rs (2 * (m : ℝ) ^ (1 - 14 * S.P.σ))) * (m : ℝ) ^ S.P.σ * T / m +
            (m : ℝ) ^ 2 * (1 + Real.log m)) ≤ ε / 7 * T := by
        refine le_trans ?_ hsmall1
        gcongr
      have z1 : (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 + rawSum S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 t) (I i) + X ≤
          (2 * C₅ ^ 2 + CH + 2) * (T + X) := by
        have y1 : rawSum S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 t) (I i) ≤ CH * T := q6.trans (by gcongr)
        have y2 : (C₅ * a) ^ 2 * (m : ℝ) ^ 3 = C₅ ^ 2 * T := by rw [hT]; ring
        rw [y2]
        have y3 : 0 ≤ (2 * C₅ ^ 2 + CH) * X := by positivity
        nlinarith
      have z3 : L * Ct * ((C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (C₅ * a) ^ 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 +
          rawSum S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 t) (I i) + X) ≤ L * (Z * (T + X)) := by
        calc _ ≤ L * Ct * ((2 * C₅ ^ 2 + CH + 2) * (T + X)) := by gcongr
          _ ≤ L * (Ct + 1) * ((2 * C₅ ^ 2 + CH + 2) * (T + X)) := by gcongr; linarith
          _ = _ := by rw [hZ]; ring
      linarith
  have hblock : ∀ t ∈ Sl, lower (((2 ^ k - 2) * (2 ^ k - 2) * (2 ^ k - 2) : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH₀ + ε) * (a ^ 2 * (m : ℝ) ^ 3))) (Zfree S 0 .open_ (blk Q m (2 ^ k - 2) hs.pos h3 r.y) (ro (blk Q m (2 ^ k - 2) hs.pos h3 r.y) lam W₀ e1 t)) := fun t ht => by
    rw [blk_low hok.pot hs.pos h3 hcP hdvd ho1 ho2 ho3 (hblk t ht).2]
    exact h12 S D m a hs hsup m2 v r (hr.mono ((min_le_left _ _).trans (min_le_right _ _))) (2 ^ k - 2) (2 ^ k - 2) (2 ^ k - 2) h3 h3 h3 (tt t) (hblk t ht).1
  have hMk := hok.toMOk
  have hτ : 0 < S.P.τ := S.P.hτ
  have Gl := FH.QF.glue_w hLay hok.pot hMk.meas hsup hw0 hw1 hU hext e1 (fun i => (he1 i).1) hSm hSl (A := S.P.τ / 2) (by positivity) (fun i t => (ampz _ _ (he1 i).2).ge)
    (fun o => o.elim (((2 ^ k - 2) * (2 ^ k - 2) * (2 ^ k - 2) : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH₀ + ε) * (a ^ 2 * (m : ℝ) ^ 3))) fun i => S.P.p * (W i).vol - (L * (Z * (T + X)) + ε / 7 * T))
    (fun t ht o _ => by
      cases o with
      | none => exact hblock t ht
      | some i => exact hx t ht i .open_ trivial)
  have p2 : (2 : ℝ) ^ k ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hkK
  have bd : ((∑ o, (bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W o)).card : ℕ) : ℝ) ≤ 450 * 4 ^ K * (m : ℝ) ^ 2 := by
    rw [Fintype.sum_option]; push_cast
    have n1 : (((2 ^ k - 2 : ℕ)) : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.sub_le (2 ^ k) 2
    have n0 : (1 : ℝ) ≤ ((2 ^ k - 2 : ℕ) : ℝ) := by exact_mod_cast h3
    have b0 : ((bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W none)).card : ℝ) ≤ 18 * (2 ^ k * m) ^ 2 := by
      refine FH.QF.bdC_le ?_ ?_ ?_ ?_
      · show (1 : ℝ) ≤ ((2 ^ k - 2 : ℕ) : ℝ) * m; nlinarith
      · show (((2 ^ k - 2) * m : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul]; gcongr
      · show (((2 ^ k - 2) * m : ℕ) : ℝ) ≤ _; rw [Nat.cast_mul]; gcongr
      · show ((2 ^ k - 2 : ℕ) : ℝ) * m ≤ _; gcongr
    have b1 : ∀ i, ((bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W (some i))).card : ℝ) ≤ 18 * (2 * m) ^ 2 := fun i => by
      obtain ⟨w1, w2, -⟩ := hcell i
      have k1 := kn_le hok.d1 (Q := W i) (by rw [w2]; exact m9) (by rw [w2]; exact hB)
      obtain ⟨-, z1, z2, z3⟩ := w1
      rw [w2] at k1 z1 z2 z3
      have z1 := (abs_le.1 z1).2; have z2 := (abs_le.1 z2).2; have z3 := abs_le.1 z3
      exact FH.QF.bdC_le (by show 1 ≤ (W i).len; linarith [z3.1]) (by show ((W i).L1 : ℝ) ≤ _; linarith) (by show ((W i).L2 : ℝ) ≤ _; linarith) (by show (W i).len ≤ _; linarith [z3.2])
    have b2 : ∑ i, ((bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W (some i))).card : ℝ) ≤ (6 * (2 ^ k) ^ 2) * (18 * (2 * m) ^ 2) := by
      refine (Finset.sum_le_sum fun i _ => b1 i).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr; exact_mod_cast hN
    have p4 : ((2 : ℝ) ^ k) ^ 2 ≤ 4 ^ K := by
      calc ((2 : ℝ) ^ k) ^ 2 ≤ (2 ^ K) ^ 2 := by gcongr
        _ = 4 ^ K := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    calc _ ≤ 18 * (2 ^ k * (m : ℝ)) ^ 2 + (6 * (2 ^ k) ^ 2) * (18 * (2 * m) ^ 2) := add_le_add b0 b2
      _ = 450 * (2 ^ k) ^ 2 * (m : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have hl2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (1 + Real.log m) ^ 2 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [Real.log_nonneg hmR]))
  have hloss : 2 * (((∑ o, (bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W o)).card : ℕ) : ℝ) * S.P.ε₀) + lossB S.P.σ Eg ε₂ T m ≤ ε / 7 * T := by
    refine le_trans ?_ hsmall2
    have e1 : ((∑ o, (bdC (Bo (blk Q m (2 ^ k - 2) hs.pos h3 r.y) W o)).card : ℕ) : ℝ) * S.P.ε₀ ≤ 450 * 4 ^ K * (m : ℝ) ^ 2 * 1 := by
      have := hok.pot.small; have := hMk.eps; gcongr
    have e2 : 0 ≤ (m : ℝ) ^ (2 + 4 * S.P.σ) := by positivity
    have e3 : 0 ≤ ε₂ * T := by positivity
    have e4 : 900 * 4 ^ K * (m : ℝ) ^ 2 ≤ 900 * 4 ^ K * ((m : ℝ) ^ 2 * (1 + Real.log m) ^ 2 + (m : ℝ) ^ (2 + 4 * S.P.σ) + ε₂ * T) := by gcongr; linarith
    unfold lossB; rw [hEg', add_mul]; linarith
  have hfin : lower (((2 ^ k - 2) * (2 ^ k - 2) * (2 ^ k - 2) : ℕ) * (S.P.p * (m : ℝ) ^ 3 - (CH₀ + ε) * (a ^ 2 * (m : ℝ) ^ 3)) + ∑ i, (S.P.p * (W i).vol - (L * (Z * (T + X)) + ε / 7 * T)) - ε / 7 * T) (Zfree S 0 ext Q lam) := by
    refine low_of (le_trans ?_ Gl)
    have ac : ∀ x y z w : ℝ≥0∞, x * y * z * w = x * (z * (y * w)) := fun x y z w => by ring
    rw [ac]
    refine le_trans ?_ (mul_le_mul_left' (mul_le_mul_left' hvS _) _)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    -- Both the boundary sum and the exponent sum range over the division.
    -- Expand them together, including the boundary term of `hloss`.
    simp only [Fintype.sum_option, Option.elim] at hloss ⊢
    linarith only [hloss]
  have hvol : ∑ i, (W i).vol + ((2 : ℝ) ^ k - 2) ^ 3 * (m : ℝ) ^ 3 = Q.vol := by
    rw [← hLay.D.vol, Fintype.sum_option, add_comm]
    congr 1
    have : 2 ≤ 2 ^ k := by omega
    show _ = (((2 ^ k - 2) * m : ℕ) : ℝ) * (((2 ^ k - 2) * m : ℕ) : ℝ) * (((2 ^ k - 2 : ℕ) : ℝ) * m)
    push_cast [Nat.cast_sub this]; ring
  refine le_trans ?_ hfin
  rw [EReal.coe_le_coe_iff, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnc : (((2 ^ k - 2) * (2 ^ k - 2) * (2 ^ k - 2) : ℕ) : ℝ) = ((2 : ℝ) ^ k - 2) ^ 3 := by
    have : 2 ≤ 2 ^ k := by omega
    push_cast [Nat.cast_sub this]; ring
  have key := sum_shell (n := 2 ^ k) (N := N) (CH := CH) (C₅ := C₅) (C₁ := Ct) (L := L) (X := X) (T := T) (p := Q.vol) (V := (m : ℝ) ^ 3)
    (Vs := ∑ i, (W i).vol) (ε := ε) (ε' := ε) (η := ε / 7) hn4 (by positivity) (by exact_mod_cast hN) hCH0 hCt0 (by linarith) hX0 hT0 hε.le
    (by positivity) (by linarith) le_rfl hε.le rfl hvol (le_refl (ε / 7 * T)) S.P.p
  rw [hnc]
  have hb1 : ((2 : ℝ) ^ k - 2) ^ 3 * (S.P.p * (m : ℝ) ^ 3 - (CH + ε) * T) ≤ ((2 : ℝ) ^ k - 2) ^ 3 * (S.P.p * (m : ℝ) ^ 3 - (CH₀ + ε) * T) := by
    have : 0 ≤ ((2 : ℝ) ^ k - 2) ^ 3 := pow_nonneg (by linarith) 3
    gcongr
  unfold errB
  push_cast
  simp only [← hT, ← hX]
  linarith only [key, hb1]



/-- Backward-compatible form using the raw decomposition hypothesis. -/
theorem OpB_S {O : Params → Box → Record → Prop} (hO : ∀ P Q l, (∀ b ∈ l.acts, b.kind = .half) → O P Q l) {cH C₁ Cρ : ℝ} (hcH : 0 < cH) (h8 : ∀ k₀', KOk P₀ c k₀' → D8atO (fun S => Supp S.Φ) O P₀ (c.kk k₀') Pal cH C₁ Cρ) (hcore : ShellDat A G14 P₀ c Pal) :
    OpBS A G14 P₀ c Pal :=
  OpB_raw hO hcH (fun k hk => RawBound.of_D8atO hcH (h8 k hk)) hcore

#print axioms OpB_raw
#print axioms blk_low
#print axioms loss_small
#print axioms OpB_S
end FH.QG.SH
