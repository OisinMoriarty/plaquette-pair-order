/-
FH.QF_Xb: **an exceptional cube has inherited data** (Lemma D.13.4; `InhSharp`), from the bounds of the fluxes, the balance of the integers on the mesh and the separation of times. No axioms, no `sorry`.
-/
import FH.QF_Int
import FH.QF_Count
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- widths of the tiles of a box -/
theorem reg_w {V : Box} {κ : ℝ} (hO : V.OnLattice) (h1 : |(V.L1 : ℝ) - V.s| ≤ κ) (h2 : |(V.L2 : ℝ) - V.s| ≤ κ) (h3 : |V.len - V.s| ≤ κ) (f : Face) (jj : ℕ) {a b : ℕ} (ha : a < 2 ^ jj) (hb : b < 2 ^ jj) :
    |(pl1 V f jj (a + 1) - pl1 V f jj a) - V.s / 2 ^ jj| ≤ 256 + κ ∧ |(pl2 V f jj (b + 1) - pl2 V f jj b) - V.s / 2 ^ jj| ≤ 256 + κ := by
  obtain ⟨l1, l2, l3, l4⟩ := hO
  have k0 : 0 ≤ κ := (abs_nonneg _).trans h1
  have p1 : (1:ℝ) ≤ 2 ^ jj := one_le_pow₀ (by norm_num)
  have kd : κ / 2 ^ jj ≤ κ := div_le_self k0 p1
  have X := fun (o : ℤ) up lo (L : ℕ) (l : (b₀ : ℤ) ∣ lo - o) (l' : b₀ ∣ L) (h : |(L : ℝ) - V.s| ≤ κ) k (hk : k < 2 ^ jj) => (show |((xplane o up lo (lo + L) jj (k + 1) : ℝ) - xplane o up lo (lo + L) jj k) - V.s / 2 ^ jj| ≤ 256 + κ by
    have := tile_width o up lo L l l' V.s κ h jj k hk
    push_cast at this; exact this.le.trans (by linarith))
  have T := fun k => (show |(tplane V jj (k + 1) - tplane V jj k) - V.s / 2 ^ jj| ≤ 256 + κ by
    have : (tplane V jj (k + 1) - tplane V jj k) - V.s / 2 ^ jj = (V.len - V.s) / 2 ^ jj := by unfold tplane; push_cast; field_simp; ring
    rw [this, abs_div, abs_of_pos (by linarith : (0:ℝ) < 2 ^ jj)]
    have : |V.len - V.s| / 2 ^ jj ≤ κ / 2 ^ jj := by gcongr
    linarith)
  have x1 := X V.ph.o.1 V.ph.up1 V.x1 V.L1 l1 l3 h1; have x2 := X V.ph.o.2 V.ph.up2 V.x2 V.L2 l2 l4 h2
  cases f
  exacts [⟨x2 a ha, T b⟩, ⟨x2 a ha, T b⟩, ⟨x1 a ha, T b⟩, ⟨x1 a ha, T b⟩, ⟨x1 a ha, x2 b hb⟩, ⟨x1 a ha, x2 b hb⟩]
theorem numA {w s ℓ' U ua ul a' : ℝ} (w1 : 1 ≤ w) (wQ : w ≤ s) (l1 : 1 ≤ ℓ') (U0 : 0 ≤ U) (ul0 : 0 ≤ ul) (hU : U ≤ ua + ul * (1 + Real.log s) / s) (ha : 2 * ua / ℓ' ^ 2 ≤ a') :
    2 * (U / ℓ' ^ 2) * w ^ 2 ≤ a' * w ^ 2 + 8 * ul * (1 + w * Real.log (2 + w)) := by
  have q0 : 0 < s := by linarith
  have l0 : 0 < ℓ' := by linarith
  have lw := log2 w1
  have l2 : 1 ≤ ℓ' ^ 2 := one_le_pow₀ l1
  have lq : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have f1 : 2 * (U / ℓ' ^ 2) * w ^ 2 ≤ 2 * ((ua + ul * (1 + Real.log s) / s) / ℓ' ^ 2) * w ^ 2 := by gcongr
  have f2 : 2 * ((ua + ul * (1 + Real.log s) / s) / ℓ' ^ 2) * w ^ 2 = 2 * ua / ℓ' ^ 2 * w ^ 2 + 2 * (ul * (1 + Real.log s) / s * w ^ 2) / ℓ' ^ 2 := by ring
  have f3 : 2 * (ul * (1 + Real.log s) / s * w ^ 2) / ℓ' ^ 2 ≤ 2 * (ul * (1 + Real.log s) / s * w ^ 2) := div_le_self (by positivity) l2
  have f4 := wlog w1 wQ
  have f5 : (1 + Real.log s) / s * w ^ 2 ≤ 4 * (w * Real.log (2 + w)) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ q0]
    have g1 := mul_le_mul_of_nonneg_left f4 (show 0 ≤ w by linarith)
    have g2 : w * w ≤ w * s := by gcongr
    have g3 : w * s * 1 ≤ w * s * Real.log (2 + w) := by gcongr
    nlinarith
  have f6 : ul * (1 + Real.log s) / s * w ^ 2 ≤ ul * (4 * (w * Real.log (2 + w))) := by
    rw [mul_div_assoc, mul_assoc]; gcongr
  have f7 : 2 * ua / ℓ' ^ 2 * w ^ 2 ≤ a' * w ^ 2 := by gcongr
  rw [f2] at f1; nlinarith
def Ccnt (d ul : ℝ) : ℝ := 8 * ul + 7 * (2 * (d + 2) + (d + 2) ^ 2)

theorem numSharp {w s B U c0 ua ul a' : ℝ} (w1 : 1 ≤ w) (wQ : w ≤ s) (b8 : 8192 ≤ B) (U0 : 0 ≤ U) (U3 : U ≤ 1) (c00 : 0 ≤ c0)
    (ul0 : 0 ≤ ul) (hU : U ≤ ua + ul * (1 + Real.log s) / s) (ha : 2 * ua / (B - 257) ^ 2 ≤ a') :
    (U + 6) * (((w + c0) / B + 2) * ((w + c0) / B + 2)) ≤
    (a' + 6 * (B ^ 2)⁻¹) * w ^ 2 + Ccnt c0 ul * (1 + w * Real.log (2 + w)) := by
  set ℓ' := B with hℓ'
  have l1 : 1 ≤ ℓ' := by linarith
  have l0 : 0 < ℓ' := by linarith
  have lw := log2 w1
  set y := w / ℓ' with hy
  have y0 : 0 ≤ y := by positivity
  have yw : y ≤ w := div_le_self (by linarith) l1
  have cz : c0 / ℓ' ≤ c0 := div_le_self c00 l1
  have cz0 : 0 ≤ c0 / ℓ' := by positivity
  have e2 : (w + c0) / ℓ' + 2 = y + (c0 / ℓ' + 2) := by rw [add_div]; ring
  rw [e2]
  set c1 := c0 / ℓ' + 2 with hc1
  have c12 : c1 ≤ c0 + 2 := by linarith
  have c10 : 0 ≤ c1 := by linarith
  have wl : w ≤ w * Real.log (2 + w) := le_mul_of_one_le_right (by linarith) lw
  have g1 : (y + c1) * (y + c1) ≤ y ^ 2 + (2 * (c0 + 2) + (c0 + 2) ^ 2) * (1 + w * Real.log (2 + w)) := by
    have h1 : 2 * c1 * y ≤ 2 * (c0 + 2) * (1 + w * Real.log (2 + w)) := by gcongr; linarith
    have h2 : c1 ^ 2 * 1 ≤ (c0 + 2) ^ 2 * (1 + w * Real.log (2 + w)) := by gcongr; linarith
    nlinarith
  have h1 := numA (ℓ' := B - 257) w1 wQ (by linarith) U0 ul0 hU ha
  have h2 : U / B ^ 2 ≤ 2 * (U / (B - 257)^2) := by
    have l : 0 < B - 257 := by linarith
    have a : U / B^2 ≤ U / (B - 257)^2 := by gcongr; linarith
    linarith [show 0 ≤ U / (B - 257)^2 by positivity]
  have z : (U + 6) * y ^ 2 = (U / B ^ 2 + 6 * (B ^ 2)⁻¹) * w ^ 2 := by
    rw [hy, hℓ']; ring
  have u := mul_le_mul_of_nonneg_right h2 (sq_nonneg w)
  have v := mul_le_mul_of_nonneg_left g1 (show 0 ≤ U+6 by linarith)
  have t := mul_le_mul_of_nonneg_right (show U+6 ≤ 7 by linarith)
    (show 0 ≤ (2 * (c0+2) + (c0+2)^2) * (1 + w * Real.log (2+w)) by positivity)
  unfold Ccnt
  linarith only [h1,z,u,v,t]
/-- the constant of the inherited data -/
def Cx0 (B : ℝ) (κ ul : ℝ) : ℝ := (2 * 1 * ((256 + κ) + 2) ^ 2 + (16 + 2 * (100 * B ^ 2)) * (2 * (256 + κ) + 7)) + 8 * ul + 7 * (2 * ((256 + κ) + 2) + ((256 + κ) + 2) ^ 2) + 6 * B + (256 + κ) + 1
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {s : D.K → ℝ} {lam : Record} {W : ℝ → Word} {L : List Ev} {P : Params} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {v : Face → ℝ} {κ r : ℝ} {J : ℕ}
/-- sizes: grain, elementary widths, fluxes -/
structure Sz (P : Params) (G : Gd) (Q : Box) (F : Fin 3 → N3 → ℤ) (v : Face → ℝ) (ℓ r Fm U : ℝ) : Prop where
  B8 : (8192 : ℝ) ≤ P.B
  l : (P.B : ℝ) - 257 ≤ ℓ
  r1 : (P.B : ℝ) ≤ r
  r2 : r ≤ 2 * P.B
  w : ∀ k, ∀ b < G.N, G.P k (b + 1) - G.P k b ≤ 3 * P.B
  F0 : 0 ≤ Fm
  b1 : Fb G.M F Fm
  b2 : Fb2 G P.ν F Fm
  U1 : ∀ f, |v f| * r ^ 2 ≤ U
  U2 : Fm / G.R ^ 2 ≤ U
  U3 : U ≤ 1
  v1 : ∀ f, |v f| ≤ 1 / 100
theorem net_rr (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) {fa fb} (Cz : Con Letter.n D lam W fa F) (C2 : Con Letter.par D lam W fb Fp) (z : ∀ c ∈ cel D.G.M, ofl F c = 0) (z2 : ∀ c ∈ cel D.G.M, ofl Fp c = 0) :
    netCount (D.V ph sd i) (rr D ph sd lam W L i) = 0 ∧ netParity (D.V ph sd i) (rr D ph sd lam W L i) = 0 := by
  have l := S.Fa.lt i hi
  have a := net_gen (ph := ph) (sd := sd) S.G S.Fa S.T S.L S.R Cz hi; have b := net_gen (ph := ph) (sd := sd) S.G S.Fa S.T S.L S.R C2 hi
  rw [tri_0 z fun k => ⟨(l k).1.le, (l k).2⟩] at a; rw [tri_0 z2 fun k => ⟨(l k).1.le, (l k).2⟩] at b
  constructor
  · unfold netCount count sumDn; exact a
  · unfold netParity parity; exact b
open Classical in
/-- pairwise separation at one site -/
theorem site_rr (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {i : ι} (hi : i ∈ D.I) {ρ : ℝ} (hg : ρ ≤ Pal.gap) (hn : ∀ κ', ∀ b ∈ lam.acts, inB (D.V ph sd i) b → ρ ≤ |s κ' - b.t|) :
    (rr D ph sd lam W L i).acts.Pairwise fun b b' => b.u.x = b'.u.x → ρ ≤ |b.t - b'.t| := by
  refine pw_rr S.G S.Fa S.T S.L hi _ (fun a b h e => by rw [abs_sub_comm]; exact h e.symm) ((S.reg.site.filter _).imp fun h e => hg.trans (h e)) (fun κ' j hc b hb _ => ?_) fun κ1 κ2 j j' hne h1 h2 e => hg.trans (gap_new S.G S.Fa S.T hi hne h1 h2 e)
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hb
  exact hn κ' b h1 (of_decide_eq_true h2)
theorem all_mem {B : ℕ} (hB : 0 < B) {V : Box} (hs : (B : ℝ) ≤ V.s) {T : Tile} (h : T ∈ allTiles B V) : T.j ≤ lastLevel B V.s ∧ T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j ∧ (B : ℝ) ≤ T.width V := by
  obtain ⟨a, b⟩ := mem_allTiles h
  obtain ⟨-, b1, b2⟩ := mem_tilesAt_D.1 b
  refine ⟨a, b1, b2, ?_⟩
  have h1 := two_pow_lastLevel_le (Q := V) hB hs
  have B0 : (0:ℝ) < B := by exact_mod_cast hB
  have h2 : (2:ℝ) ^ T.j ≤ 2 ^ lastLevel B V.s := pow_le_pow_right₀ (by norm_num) a
  unfold Tile.width; rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ B0] at h1; nlinarith
set_option maxHeartbeats 1000000 in
theorem exc_ok (S : Sup Pal P D Q ℓ ph sd s lam W L F Fp v κ r J) {Fm U : ℝ} (Z : Sz P D.G Q F v ℓ r Fm U) {i : ι} (hi : i ∈ D.I) {fa fb} (Cz : Con Letter.n D lam W fa F) (C2 : Con Letter.par D lam W fb Fp) (z : ∀ c ∈ cel D.G.M, ofl F c = 0) (z2 : ∀ c ∈ cel D.G.M, ofl Fp c = 0)
    {κ' ua ul a' Cm : ℝ} (hO : (D.V ph sd i).OnLattice) (n1 : |((D.V ph sd i).L1 : ℝ) - sd i| ≤ κ') (n2 : |((D.V ph sd i).L2 : ℝ) - sd i| ≤ κ') (n3 : |(D.V ph sd i).len - sd i| ≤ κ')
    (sB : (P.B : ℝ) ≤ sd i) (sQ : sd i ≤ Q.s) (ul0 : 0 ≤ ul) (hU : U ≤ ua + ul * (1 + Real.log Q.s) / Q.s) (ha : 2 * ua / ((P.B : ℝ) - 257) ^ 2 ≤ a') (Bdy : b₀ ∣ P.B) (hCm : Cx0 P.B κ' ul ≤ Cm) (hCount : Ccnt (256 + κ' + κ) ul ≤ Cm)
    {ρ : ℝ} (hρ : (sd i) ^ (-Cm) ≤ ρ) (hg : ρ ≤ Pal.gap) (hn : ∀ κ', ∀ b ∈ lam.acts, ρ ≤ |s κ' - b.t|)
    (hp : ∀ j ≤ 2 ^ lastLevel P.B (sd i), (∀ κ', ρ ≤ |s κ' - tplane (D.V ph sd i) (lastLevel P.B (sd i)) j|) ∧ ∀ b ∈ lam.acts, ρ ≤ |b.t - tplane (D.V ph sd i) (lastLevel P.B (sd i)) j|) :
    InhSharp P Cm a' (D.V ph sd i) (rr D ph sd lam W L i) := by
  classical
  have b8 := Z.B8
  have Vs : (D.V ph sd i).s = sd i := rfl
  have hB : 0 < P.B := by have : (0:ℝ) < P.B := by linarith
                          exact_mod_cast this
  have k0 : 0 ≤ κ' := (abs_nonneg _).trans n1
  have U0 : 0 ≤ U := (mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans (Z.U1 .thi)
  set ℓ' := (P.B : ℝ) - 257 with hℓ'
  have l1 : 1 ≤ ℓ' := by linarith
  have l0 : 0 < ℓ' := by linarith
  have q0 : 0 < Q.s := by linarith
  set c0 := 256 + κ' with hc0
  have c00 : 0 ≤ c0 := by positivity
  have B2 : (0:ℝ) < P.B := by linarith
  have pa : 0 ≤ 2 * 1 * (c0 + 2) ^ 2 + (16 + 2 * (100 * (P.B:ℝ) ^ 2)) * (2 * c0 + 7) := by positivity
  have pb : 0 ≤ 7 * (2 * (c0 + 2) + (c0 + 2) ^ 2) := by positivity
  unfold Cx0 at hCm
  obtain ⟨m1, m2⟩ := net_rr S hi Cz C2 z z2
  have key : ∀ T ∈ allTiles P.B (D.V ph sd i), (T.k1 < 2 ^ T.j ∧ T.k2 < 2 ^ T.j) ∧ 1 ≤ T.width (D.V ph sd i) ∧ (P.B:ℝ) ≤ T.width (D.V ph sd i) ∧ T.width (D.V ph sd i) ≤ Q.s ∧
      |(pl1 (D.V ph sd i) T.f T.j (T.k1 + 1) - pl1 (D.V ph sd i) T.f T.j T.k1) - T.width (D.V ph sd i)| ≤ c0 ∧ |(pl2 (D.V ph sd i) T.f T.j (T.k2 + 1) - pl2 (D.V ph sd i) T.f T.j T.k2) - T.width (D.V ph sd i)| ≤ c0 := fun T hT => by
    obtain ⟨-, t1, t2, t3⟩ := all_mem hB (V := D.V ph sd i) sB hT
    obtain ⟨w1, w2⟩ := reg_w hO n1 n2 n3 T.f T.j t1 t2
    refine ⟨⟨t1, t2⟩, by linarith, t3, ?_, w1, w2⟩
    exact (div_le_self (by rw [Vs]; linarith) (one_le_pow₀ (by norm_num))).trans sQ
  refine ⟨wf_rr S.G S.Fa S.T S.L S.R hi, half_rr S.R i, m1, m2, fun T hT => ?_, fun T hT hf => ?_, fun T hT hw hf => ?_, fun b hb j hj => ?_, ?_⟩
  · obtain ⟨⟨t1, t2⟩, w1, wB, wQ, x1, x2⟩ := key T hT
    set w := T.width (D.V ph sd i) with hw
    have e1 : ∀ x, |x - w| ≤ c0 → x / ℓ' + 2 ≤ (w + c0) / ℓ' + 2 := fun x h => by have := (abs_le.1 h).2; gcongr; linarith
    have FL := S.flx hi hO (K := 100 * (P.B:ℝ) ^ 2) (ℓ' := ℓ') Z.F0 Z.b1 Z.b2 Z.U1 Z.U2 (by have := Z.r2; have := Z.r1; nlinarith) (fun a ha b hb => by
      rw [el_card S.G ha hb]
      have u1 := Z.w 0 a ha; have u2 := Z.w 1 b hb
      have g1 := Xm S.G 0 ha; have g2 := Xm S.G 1 hb
      have u1 : ((D.G.X 0 (a + 1) - D.G.X 0 a : ℤ) : ℝ) ≤ 3 * P.B := by push_cast; exact u1
      have u2 : ((D.G.X 1 (b + 1) - D.G.X 1 b : ℤ) : ℝ) ≤ 3 * P.B := by push_cast; exact u2
      have g1 : (0:ℝ) ≤ ((D.G.X 0 (a + 1) - D.G.X 0 a : ℤ) : ℝ) := by exact_mod_cast (by omega : (0:ℤ) ≤ _)
      have g2 : (0:ℝ) ≤ ((D.G.X 1 (b + 1) - D.G.X 1 b : ℤ) : ℝ) := by exact_mod_cast (by omega : (0:ℤ) ≤ _)
      have := mul_le_mul u1 u2 g2 (by linarith); nlinarith) (by have := Z.U3; nlinarith) l0 Z.l (by have := Z.r1; linarith) T.f t1 t2 (e1 _ x1) (e1 _ x2)
    have N := numT (K := 100 * (P.B:ℝ) ^ 2) U0 Z.U3 (by positivity) w1 l1 c00
    refine (FL.trans N).trans ?_
    have lw := log2 w1
    have e2 := numA w1 wQ l1 U0 ul0 hU ha
    have g0 : 0 ≤ 1 + w * Real.log (2 + w) := by positivity
    have e3 : ((2 * 1 * (c0 + 2) ^ 2 + (16 + 2 * (100 * (P.B:ℝ) ^ 2)) * (2 * c0 + 7)) + 8 * ul) * (1 + w * Real.log (2 + w)) ≤ Cm * (1 + w * Real.log (2 + w)) := by gcongr; linarith
    linarith
  · obtain ⟨⟨t1, t2⟩, w1, wB, wQ, x1, x2⟩ := key T hT
    set w := T.width (D.V ph sd i) with hw
    have CN := S.cntSharp hi hO Z.F0 Z.b1 Z.U1 Z.U2 Z.U3 b8 Bdy Z.r1 Z.l hf t1 t2
      (x := w + c0) (by linarith [(abs_le.1 x1).2]) (by linarith [(abs_le.1 x2).2])
    rw [add_assoc w c0 κ] at CN
    have p := log2 w1
    refine CN.trans ((numSharp w1 wQ b8 U0 Z.U3 (add_nonneg c00 S.nq.k0) ul0 hU ha).trans ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_right hCount (by positivity)) _
  · obtain ⟨⟨t1, t2⟩, w1, wB, wQ, x1, x2⟩ := key T hT
    have a1 := (abs_le.1 x1).1; have a2 := (abs_le.1 x2).1
    have M := S.mob hi hO (w' := 3 * P.B) Z.w (by have := Z.r2; linarith) Z.v1 hf t1 t2 (by linarith) (by linarith)
    have : wf T.f (rr D ph sd lam W L i) = if T.f = .tlo then (rr D ph sd lam W L i).wlo else (rr D ph sd lam W L i).whi := by
      generalize T.f = f at hf ⊢; cases f <;> simp [Face.temporal] at hf <;> rfl
    rw [← this]; exact M
  · refine hρ.trans ?_
    obtain ⟨p1, p2⟩ := hp j hj
    rcases List.mem_append.1 hb with h | h
    · exact p2 b (List.mem_of_mem_filter h)
    · obtain ⟨κ1, j1, -, rfl⟩ := (mem_hv S.G S.Fa S.T S.L hi b).1 h
      exact p1 κ1
  · exact (site_rr S hi hg fun κ1 b hb _ => hn κ1 b hb).imp fun h e => hρ.trans (h e)
end FH.QF
#print axioms FH.QF.exc_ok
