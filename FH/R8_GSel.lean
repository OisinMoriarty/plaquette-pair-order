/-
FH.R8_GSel. A single marked torus potential for Parts D and G.
G14Exact supplies a representation of a state at each sufficiently large side.
The selected prefix uses that representation at the torus side d, while the
state itself reads the prefix at the represented side D. No conclusion
depends on matching the choices at two different sides.
-/
import FH.R8_GPrep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
open FH.T.U.X (G14Exact)
open FHG (Model Fix3 Par Thr InI Sub Pref prm HC)
open FH.T (pull XF caseOf)

variable {rk : RankRule} {M : Model} {F : Fix3} {h : HC}
  {e2s s₀ d0 : ℝ} {t : Thr}

def Represents (rk : RankRule) (M : Model) (F : Fix3) (h : HC) (e2s : ℝ) (t : Thr)
    (s₀ : ℝ) (S : State) (d : ℕ) (Φ : MPot) : Prop :=
  ∃ (q : Par) (μ m D L₁ p : ℝ) (H Ha : ℝ≥0∞),
    S = st (setP (caseOf M F q μ m D H Ha) p) ∧ (d : ℝ) ≤ D ∧
    FHGR.U.SPrAll (pull rk) M F q t s₀ D ∧ InI M F q D μ ∧ Sub M q.ε μ m ∧ p = (prm M F q μ m).p ∧
    (∀ J, FHG.TorOk F d J → FHGR.Hyp14 M F q h e2s L₁ μ d J) ∧ Φ = Pref M F q μ d

open Classical in
def selected (rk : RankRule) (M : Model) (F : Fix3) (h : HC) (e2s : ℝ) (t : Thr)
    (s₀ : ℝ) (S : State) (d : ℕ) : MPot :=
  if e : ∃ Φ, Represents rk M F h e2s t s₀ S d Φ then e.choose else 0

theorem selected_ok {S : State} {d : ℕ}
    (hg : G14Exact rk M F h e2s t s₀ d0 S d) (hd : d0 ≤ (d : ℝ)) :
    Represents rk M F h e2s t s₀ S d (selected rk M F h e2s t s₀ S d) := by
  obtain ⟨q, μ, m, D, L₁, p, H, Ha, hS, hdD, hs, hi, hsub, heq, hh⟩ := hg hd
  have e : ∃ Φ, Represents rk M F h e2s t s₀ S d Φ :=
    ⟨Pref M F q μ d, q, μ, m, D, L₁, p, H, Ha, hS, hdD, hs, hi, hsub, heq, hh, rfl⟩
  unfold selected
  rw [dif_pos e]
  exact e.choose_spec

/-- The common domain of the change-of-prefix estimate for D.11 and D.16. -/
def Standing (G : State → ℕ → Prop) (c : DConst) (S : State) (D : ℝ) : Prop :=
  Tori G c S D ∧ PriceOk c.str S ∧ DR.MeasOk S.Φ

variable [FHGR.U.Item3] {rk₀ : FH.B.RankRule}
local notation "rkF" => FH.W.rkF rk₀

theorem selected_pfx (bc : FHGR.U.W.PartBC rk₀ M) (hM : M.Ok) (pb : FHGR.Pbd M)
    (hF : FHGR.U.Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) :
    ∃ t₀ : Thr, ∀ t : Thr, (∀ q : Par, q.Ok F t → q.Ok F t₀) → ∀ (d0 e2s : ℝ) (h : HC)
      (P₀ : Params) (c : DConst),
      KQ.Pfx P₀ c (Standing (G14Exact rkF M F h e2s t s₀ d0) c)
        (selected rkF M F h e2s t s₀) := by
  obtain ⟨t1, d1, h1⟩ := (FHGR.U.W.c11_forms bc hM pb).2.1 F hF hτ s₀
  obtain ⟨t2, L0, hL, h2⟩ := FH.HX.Cu.tail_inc (FHGR.U.W.field_lc0 bc pb)
    (FHGR.U.W.field_c10z bc) (FHGR.U.W.field_c11 bc) F hF hτ s₀
  refine ⟨t1.sup t2, fun t ho d0 e2s h P₀ c => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max d0 d1) L0)
  refine ⟨1 / 100, N, fun S R _ hO d hNd hd hl => ?_⟩
  obtain ⟨⟨hd0,hd1⟩,hdL⟩ := (show (d0 ≤ (d : ℝ) ∧ d1 ≤ (d : ℝ)) ∧ L0 ≤ (d : ℝ) from by
    have : max (max d0 d1) L0 ≤ (d : ℝ) := hN.le.trans (by exact_mod_cast hNd)
    simpa only [max_le_iff] using this)
  have dpos : (0 : ℝ) < d := lt_of_lt_of_le zero_lt_one (hL.trans hdL)
  obtain ⟨q, μ, m, D, L₁, p, H, Ha, hS, hdD, spr, hi, hs, -, _, eq⟩ :=
    selected_ok (hO.1 d hd (by exact_mod_cast dpos) hl) hd0
  rw [eq, hS]
  have qo := ho q spr.1
  have mono : ∀ s, 0 < s → s ≤ D → InI M F q s μ :=
    fun s h0 h => FHG.InI.mono hF hM qo.e0.1 h0 h hi
  have pd := h1 q d hd1 (FHGR.U.SPrAll.mono hF ⟨qo.left, spr.2⟩ hdD) μ m (mono d dpos hdD) hs
  have g := hF.x.gap.1
  have dOne : 1 ≤ D := (hL.trans hdL).trans hdD
  obtain ⟨B, hB, β, a, b⟩ := h2 q D d μ m hdL hdD hi hs ⟨qo.right, fun s s1 s2 => by
    have s0 : 0 < s := by have := qo.Df.2; linarith
    exact spr.2.1 s μ m s1 s2 (mono s s0 (s2.trans (by nlinarith))) hs, spr.2.2 D μ m dOne hi hs⟩
  exact ⟨pd, B, hB, β, fun X x => (abs_sub_comm _ _).le.trans (a X x []), b⟩

end FH.R8
#print axioms FH.R8.selected_pfx
