/-
  Uniform parameters of Operation B. The only remaining construction
  required here is a family of ordinary ports and seam words for the
  already balanced shell tables.
-/
import FH.SH_BRealize
open MeasureTheory Filter Topology
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {P₀ : Params} {A : PriorPreds} {G14 : State → ℕ → Prop} {c : DConst} {Pal : Palette}

def stdCap (Pal : Palette) (K : ℕ) : ℝ := 2 * (2 ^ K : ℝ)^3 * Pal.N
def rawCap (K : ℕ) : ℝ := 2 * (2 ^ K : ℝ)^2
theorem std_nonneg (Pal : Palette) (K : ℕ) : 0 ≤ stdCap Pal K := by unfold stdCap; positivity
theorem raw_nonneg (K : ℕ) : 0 ≤ rawCap K := by unfold rawCap; positivity
theorem raw_limit {k K b : ℕ} (hk : k ≤ K) (h : 2 ^ k = b + 2) :
    (Fintype.card (Rep b) : ℝ) ≤ rawCap K := by
  have he : (b : ℝ) ≤ 2 ^ K := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    exact_mod_cast (show b ≤ 2 ^ K by omega)
  simp only [Rep, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
  calc (b : ℝ) * (b * 2) = 2 * (b : ℝ)^2 := by ring
    _ ≤ _ := by unfold rawCap; gcongr

def Construction (Pal : Palette) : Prop :=
  ∀ {Q : Box} {m b k K : ℕ} {r : CellRec} {P : Params} {c : DConst} {lam : Record}
    {a Mv ω : ℝ} {v : V3_D} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2},
    ∀ d : Frame Q m b r, Outer P Q k m → 2 ^ k = b + 2 → k ≤ K → D1 P c →
      Pal.Fits P.B → 2 * (P.B^2 + 16) ≤ Pal.N →
      PortsB Pal P a ω k v Q lam → 0 ≤ a → ω ≤ 1 → (∀ f : Face, |f.dot v| ≤ Mv) →
      (|Mv| + 2) * a * (2 * (P.B : ℝ))^2 ≤ 1 →
      Matches (b+2) (Bd Letter.n (coarse Q (b+2) m) lam) (charge Letter.n m d.hm r) F →
      Matches (b+2) (Bd Letter.par (coarse Q (b+2) m) lam) (charge Letter.par m d.hm r) Fp →
      (∀ i u, incident (b+2) i u → |(F i u : ℝ) - aim P m a v i| ≤ a * (m : ℝ)^2) →
      ∃ Kt, Plan d Pal P lam F Fp (stdCap Pal K) ((|Mv| + 2) * a) Kt

theorem shell_of (hfit : Pal.Fits P₀.B) (hnum : 2 * (P₀.B^2 + 16) ≤ Pal.N)
    (hc : Construction Pal) : ShellDat A G14 P₀ c Pal := by
  intro CH Mv
  refine ⟨|Mv| + 2, by positivity, fun k₀' _ κ hκ K => ?_⟩
  by_cases hex : ∃ S, SOk P₀ (c.kk k₀') S
  swap
  · exact ⟨0, 7, 0, le_rfl, 1, one_pos, 1, one_pos,
      fun ε _ _ k _ _ S D m a hs => absurd ⟨S, hs.ok⟩ hex⟩
  obtain ⟨S₀, hs₀⟩ := hex
  have hσ : 0 < P₀.σ := by rw [← hs₀.same.σ]; exact hs₀.exp.σpos
  have hg : 0 < γp P₀ := by
    rw [γp, ← hs₀.same.σ]
    linarith [hs₀.exp.s1, hs₀.exp.θpos, hs₀.exp.θγ]
  obtain ⟨dq, hdq⟩ := q_small hσ
  have hsmall : Tendsto (fun x : ℝ => (|Mv| + 2) * (κ⁻¹ * x ^ (-γp P₀)) * (2 * (P₀.B : ℝ))^2)
      atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hg).const_mul κ⁻¹).const_mul (|Mv| + 2)).mul_const ((2 * (P₀.B : ℝ))^2)
  obtain ⟨da, hda⟩ := eventually_atTop.1 (hsmall.eventually_le_const one_pos)
  let C := stdCap Pal K
  let R := rawCap K
  let Dg := max (max dq da) (max (threshold K κ)
    (max (P₀.B : ℝ) (max (4 * (C + R + 2)) (max (1 / Pal.len) (1 / Pal.gap)))))
  refine ⟨budget Pal P₀.τ P₀.σ C R, 7, Dg, budget_pos hσ (std_nonneg _ _) (raw_nonneg _),
    1, one_pos, tol K, tol_pos K, ?_⟩
  intro ε hε _ k h2 hk S D m a hs _ hm qP hq _ v r hr hv Q lam hcv hlat hL1 hL2 hlen hQs ho1 ho2 ho3 hp
  have hd := hs.ok.d1
  have hmx : (1 : ℝ) ≤ m := by exact_mod_cast hs.pos
  have hm0 : 0 < (m : ℝ) := by linarith
  have ha : 0 < a := lt_of_lt_of_le (by positivity) hs.amp.1
  simp only [Dg, max_le_iff] at hm
  obtain ⟨⟨hq', ha'⟩, hd', hB, hm', hl', hg'⟩ := hm
  have hfit' : Pal.Fits S.P.B := by rw [hs.ok.same.B]; exact hfit
  have hnum' : 2 * (S.P.B^2 + 16) ≤ Pal.N := by rw [hs.ok.same.B]; exact hnum
  have hsmall' : (|Mv| + 2) * a * (2 * (S.P.B : ℝ))^2 ≤ 1 := by
    have hA : a ≤ κ⁻¹ * (m : ℝ)^(-γp P₀) := by
      rw [γp, ← hs.ok.same.σ]; exact hs.amp.2
    rw [hs.ok.same.B]
    refine le_trans ?_ (hda _ ha')
    gcongr
  have ho : Outer S.P Q k m := ⟨hlat, hcv, hL1, hL2, hlen, hQs, B8 hd,
    by rw [hs.ok.same.B]; exact_mod_cast hB, hs.dvd⟩
  have hR := ho.ro hfit' hp.std
  obtain ⟨F, Fp, hF, hFp, herr⟩ := tables ho (by omega) hfit' hp hr ha.le (tol_pos K).le
  have hn : 4 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) h2
  obtain ⟨b, hb, he⟩ : ∃ b : ℕ, 0 < b ∧ 2^k = b+2 := ⟨2^k - 2, by omega, by omega⟩
  have d := frame_of ho he hb hq ho1 ho2 ho3 (geo_of hr)
  rw [he] at hF hFp hR
  have ht : tol K ≤ 1 := by
    have := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := K)
    rw [tol, div_le_one (by positivity)]
    linarith
  have hE := err_le (S := S) hk hκ hmx hd' hs.ok.exp.σpos hs.amp.1
  obtain ⟨kit, hplan⟩ := hc d ho he hk hd hfit' hnum' hp ha.le ht hv hsmall' hF hFp
    (fun i u hu => (herr i u (by rw [he]; exact hu)).trans hE)
  have hQ : qAp S.P m ≤ qpr S.P m / 2 := by
    simp only [qAp, qpr, hs.ok.same.σ, hs.ok.same.K]
    exact hdq _ hq'
  have H := hplan.realize hF hFp hr hp.std hR hs.ok.exp hd hε.le
    (std_nonneg Pal K) (raw_limit hk he) hm' hl' hg' hQ
  rw [show budget Pal S.P.τ S.P.σ (stdCap Pal K) (rawCap K) = budget Pal P₀.τ P₀.σ C R by
    rw [hs.ok.same.τ, hs.ok.same.σ]] at H
  rw [he]
  exact H

#print axioms shell_of
end FH.QG.SH.B
