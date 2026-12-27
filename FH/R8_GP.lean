/-
FH.R8_GP. (GP) is a consequence of the actual lower bound in Theorem G.14
for each of the two exponents, the exact price and C.11 on S-prior
sides. In particular there is no extra periodic lower-bound hypothesis.
-/
import FH.R8_GSel
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
open FH.T.U.X (G14Exact)
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf)

variable [FHGR.U.Item3] {rk : RankRule} {M : Model} {F : Fix3} {h : HC}
  {e2s s₀ d0 : ℝ} {t : Thr} {cp e2 : ℝ}

/-- The half of G28 used by Part D, including the second exponent. -/
def G28L (rk : RankRule) (M : Model) (h : HC) (cp e2 : ℝ) : Prop :=
  ∀ F : Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ CK > 0, ∃ t : Thr,
    ∀ a₀ > 0, ∀ z : V3_D, ∀ ε > 0, ∃ dmin : ℕ, ∀ q : Par, q.Ok F t →
    ∀ L₁ μ m (d J R : ℕ), dmin ≤ d → FHGR.U.Set14 (pull rk) M F q h s₀ CK L₁ μ m d J R →
    (∃ e ≤ e2, FHGR.Eps2 M F q μ d J e) → ∀ a, (a = a₀ * (d : ℝ) ^ (-F.γ) ∨ a = a₀ * (d : ℝ) ^ (-F.γ')) →
      cp * FHG.sq3 z - ε ≤ (a ^ 2)⁻¹ * (FHG.Pp M F q μ m d J (a • z) - (prm M F q μ m).p)

theorem g28l_of (g14 : FHGR.U.G_14 (pull rk) M) (h : HC) :
    ∃ cp > 0, ∃ e2 > 0, G28L rk M h cp e2 := by
  obtain ⟨cp, hcp, Cp, -, e2, he2, H⟩ := g14 h
  refine ⟨cp, hcp, e2, he2, fun F hF hτ s₀ => ?_⟩
  obtain ⟨Cθ, -, K⟩ := H F.θ hF.θ.1 hF.θ.2
  obtain ⟨CK, hk, t, G, -⟩ := K F hF rfl hτ s₀
  refine ⟨CK, hk, t, fun a₀ ha z ε hε => ?_⟩
  obtain ⟨dmin, f⟩ := G a₀ ha z ε hε
  exact ⟨dmin, fun q hq L₁ μ m d J R hd hset he a h =>
    (f q hq L₁ μ m d J R hd hset he a h).1⟩

omit [FHGR.U.Item3] in
theorem tor_self {d : ℕ} (hd : b₀ ∣ d) (hc : 1 ≤ F.Cp) : FHG.TorOk F d d := by
  have ev : Even d := by
    obtain ⟨n, rfl⟩ := hd
    exact ⟨128 * n, by unfold b₀; ring⟩
  exact ⟨ev, ev, le_rfl, le_mul_of_one_le_left (by positivity) hc⟩

/-- The earlier pressure comparison, retained for the independent PressComparison equivalence. -/
def Press (rk : RankRule) (M : Model) (F : Fix3) (Cp str s₀ : ℝ) : Prop :=
  ∃ t : Thr, ∀ (q : Par) (D μ m : ℝ), 1 ≤ D → FHGR.U.SPrAll (pull rk) M F q t s₀ D →
    InI M F q D μ → Sub M q.ε μ m → FHGR.U.PotOkM q.ε₀ (Pref M F q μ D) →
    ∃ p, |p - (prm M F q μ m).p| ≤ Cp / D ∧ PresOk str (st (setP (caseOf M F q μ m D ⊤ ⊤) p))

set_option maxHeartbeats 1000000 in
theorem selected_gp {c : DConst}
    (h28 : G28L rk M h cp e2) (hcp : 0 < cp) (he : e2s ≤ e2)
    (hM : M.Ok) (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ)
    (hD : FHGR.U.C11D (pull rk) M) :
    ∃ t₀ : Thr, ∀ t : Thr, (∀ q : Par, q.Ok F t → q.Ok F t₀) → ∀ d0 : ℝ,
      GP F.X.P₀ c (DT.tor (selected rk M F h e2s t s₀))
        (KQ.GPr (G14Exact rk M F h e2s t s₀ d0) c) cp := by
  obtain ⟨td, dd, hd⟩ := hD F hF hτ s₀
  obtain ⟨CK, -, tg, hg⟩ := h28 F hF hτ s₀
  refine ⟨td.sup tg, fun t ho d0 => ⟨hcp, ?_⟩⟩
  intro S d hs ht α hα a₀ ha z ε hε
  obtain ⟨d28, h28⟩ := hg a₀ ha z (ε / 2) (by positivity)
  obtain ⟨d9, h9⟩ := FHGR.U.hyp9v (rk := pull rk) (t := t) (s₀ := s₀) hF hM CK
  have tr : Tendsto (fun n => (d n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually_ge_atTop 4, ht.eventually_ge_atTop d28,
    tr.eventually_ge_atTop d0, tr.eventually_ge_atTop dd, tr.eventually_ge_atTop d9] with n d4 h28n d0n ddn d9n
  have dn : 0 < d n := by omega
  have dr : 0 < (d n : ℝ) := by exact_mod_cast dn
  obtain ⟨_, dvd, gn, -⟩ := hs n
  obtain ⟨q, μ, m, D, L₁, p, H, Ha, hS, hdD, spr, hi, hsub, heq, hh, eq⟩ := selected_ok gn d0n
  have qo := ho q spr.1
  have dI := FHG.InI.mono hF hM qo.e0.1 dr hdD hi
  have pd := hd q (d n) ddn (FHGR.U.SPrAll.mono hF ⟨qo.left, spr.2⟩ hdD) μ m dI hsub
  have tor := tor_self dvd hF.cp
  have hn := h9 q spr.1 D spr (d n) (d n) d9n hdD tor μ m dI hsub
  obtain ⟨h7, ⟨R, hR⟩, e, he', hE⟩ := hh _ tor
  let a := a₀ * (d n : ℝ) ^ (-α)
  have hlow := h28 q qo.right L₁ μ m (d n) (d n) R h28n
    ⟨d4, h7, hn, hR⟩ ⟨e, he'.trans he, hE⟩ a
    (by unfold a; rcases hα with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl)
  have hprs : p - (prm M F q μ m).p ≤ ε / 2 * a ^ 2 := by
    rw [heq, sub_self]
    positivity
  dsimp only
  rw [zper_tor _ _ _ _ dvd dn, eq, hS]
  exact gp_log (P := prm M F q μ m) pd dn (by unfold a; positivity : 0 < a) hprs hlow

end FH.R8
#print axioms FH.R8.selected_gp
