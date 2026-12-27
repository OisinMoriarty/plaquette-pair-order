/-
FH.DT_Pfx. Open the torus at an arbitrary offset in space and time and
replace the prefix by the potential of the state. On every regular
history this costs at most (118 + |C|) m², uniformly in the offset, if
the prefix difference has incidence B with m³ B ≤ C. This gives D.11
with the same Pfx input used in D.16(i).
-/
import FH.DT_Cost
import FH.DT_D11
import FH.KQ_Low
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.BR Classical

section
variable {m : ℕ} {y : Site × ℝ} (hm : 0 < m) (he : Even m) (y0 : 0 ≤ y.2) (y1 : y.2 < m)
  {S : State} (ok : PotOk S.P S.Φ) (empty : ∀ H, S.Φ ∅ H = 0)
  {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM S.P.ε₀ Φ)
  {B : ℝ} {δ : Finset Cell → ℝ}
  (hd : ∀ X H, |Φ X H [] - S.Φ X H| ≤ δ X) (id : Inc δ B)
include hm he y0 y1 ok empty hΦ hd id

theorem cut_open (w : Word) (base : List Timed) (H : History)
    (agree : ∀ a j, Period m y.1 a j → ∀ X, Str (cutBox m hm y) X →
       AgreeOn (shiftCells a j X) (H.shift a j) (FHG.liftH m m w base)) :
    FHG.PhiT Φ m m w base [] ≤ PhiOpen S.Φ (cutBox m hm y) H +
      (2 * ((bdC (cutBox m hm y)).card * S.P.ε₀) + 64 * S.P.ε₀ + (m : ℝ) ^ 3 * B) := by
  set Q := cutBox m hm y
  set T := fund m y
  obtain ⟨β,b,i⟩ := hΦ.norm
  have bn : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b X H [])
  have dn : ∀ X, 0 ≤ δ X := fun X => (abs_nonneg _).trans (hd X H)
  have ms : Summable fun X => if Q.inside X then S.Φ X H else 0 := sel_summable ok Q .open_ H
  obtain ⟨cs,cb⟩ := cost_bound hm bn dn i id T Q
  let U := major m T Q β δ S.Φ H
  have su : Summable U := ms.add cs
  have u : ∀ X, U X < 0 → X.Nonempty ∧ X ⊆ T :=
    major_neg (empty H) (fun _ h => inside_fund hm h) bn dn
  rw [phi_t_sum hΦ.toPotOkM hm y]
  refine le_trans (b := ∑ z ∈ T, ∑' X, share z X * U X) (Finset.sum_le_sum ?_) ((sums_le su u).trans ?_)
  · intro z hz
    obtain ⟨a,j,P,hc⟩ := center hm he y0 y1 hz
    refine tt_le hΦ.toPotOkM su hc _ ?_
    exact major_one hΦ (fun X h => b X h []) (fun X => hd X H) hz (fund_cm hm hz) P (agree a j P)
  · unfold U major PhiOpen
    rw [ms.tsum_add cs]
    refine add_le_add_left ?_ _
    have eq : (T.card : ℝ) = (m : ℝ) ^ 3 := by unfold T; rw [fund_card]; push_cast; rfl
    have mr : (0 : ℝ) < m := by exact_mod_cast hm
    rw [eq,show (m : ℝ) ^ 3 * (64 / (m : ℝ) ^ 3 * S.P.ε₀) = 64 * S.P.ε₀ by field_simp] at cb
    exact cb

theorem cut_del {C : ℝ} (hC : (m : ℝ) ^ 3 * B ≤ C)
    (w : Word) (base : List Timed) (H : History)
    (agree : ∀ a j, Period m y.1 a j → ∀ X, Str (cutBox m hm y) X →
       AgreeOn (shiftCells a j X) (H.shift a j) (FHG.liftH m m w base)) :
    FHG.PhiT Φ m m w base [] ≤ PhiDel S.Φ (cutBox m hm y) H + (118 + |C|) * (m : ℝ) ^ 2 := by
  set Q := cutBox m hm y
  have q := cut_open hm he y0 y1 ok empty hΦ hd id w base H agree
  have d := (abs_le.1 (KG.phi_del ok Q H)).1
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have q1 : 1 ≤ Q.len := m1
  have card : ((bdC Q).card : ℝ) ≤ 18 * (m : ℝ) ^ 2 := by
    refine (bdC_card q1).trans (le_of_eq ?_)
    unfold FH.B.bArea Q cutBox; dsimp only; ring
  have e1 := ok.small
  have cost : (bdC Q).card * S.P.ε₀ ≤ 18 * (m : ℝ) ^ 2 := (mul_le_of_le_one_right (Nat.cast_nonneg _) e1).trans card
  have b1 := one_le_pow₀ m1 (n := 2)
  have b2 := mul_le_mul_of_nonneg_left b1 (abs_nonneg C)
  linarith [le_abs_self C]

theorem cut_reg {C : ℝ} (hC : (m : ℝ) ^ 3 * B ≤ C) (hm2 : 2 ≤ m) {h : THist} (R : RegT m y h) :
    FHG.PhiT Φ m m (wp m h.1) (decode m (h.timed m)) [] ≤
      PhiDel S.Φ (cutBox m hm y) (boxH m y h) + (118 + |C|) * (m : ℝ) ^ 2 := by
  obtain ⟨n,k,l,ts,ev,s,e,t,f,hh,Cfg⟩ := as_cfg y0 y1 R
  have hr := R.run
  rw [hh,timed_bT Cfg.mono Cfg.mv] at hr
  rw [hh,decode_timed hm2 _ Cfg.mono Cfg.mv]
  refine cut_del hm he y0 y1 ok empty hΦ hd id hC _ _ _ (fun a j P X hs => ?_)
  exact Cfg.agree_sh hm2 hr P hs
end

variable {A : PriorPreds} {P₀ : Params} {c : DConst} {G14 : State → ℕ → Prop}
  {Ok : State → ℝ → Prop} {Φp : State → ℕ → FHG.MPot}

/-- The prefix comparison suffices at large sizes, uniformly across the states to which Part D is being applied. -/
theorem cut_pf_tail (pf : KQ.Pfx P₀ c Ok Φp)
    (hOk : ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → Ok S D)
    (hsupp : ∀ S, SOk P₀ c S → ∀ h, S.Φ ∅ h = 0) :
    CutPot A G14 P₀ c (tor Φp) := by
  obtain ⟨C,m₀,pr⟩ := pf
  obtain ⟨m₁,h1⟩ := hOk
  refine ⟨118 + |C|,by positivity,max m₀ m₁,fun S D κ m a hs hm y y0 y1 h R => ?_⟩
  obtain ⟨p0,p1⟩ := max_le_iff.1 hm
  obtain ⟨hΦ,B,hB,δ,hd,id⟩ := pr S D hs.ok.toStateOk (h1 S D κ m a hs p1) m p0 hs.dvd hs.le
  have he : Even m := by
    obtain ⟨k,hk⟩ := hs.dvd
    rw [hk]
    exact (by decide : Even b₀).mul_right k
  have hm2 : 2 ≤ m := (by norm_num [b₀] : 2 ≤ b₀).trans (Nat.le_of_dvd hs.pos hs.dvd)
  exact cut_reg hs.pos he y0 y1 hs.ok.pot (hsupp S hs.ok) hΦ hd id hB hm2 R

/-- **Lemma D.11** for the torus of Part G, including the case where prefix control starts at a fixed threshold. -/
theorem d11_pf_tail (O : Site → Prop) (pf : KQ.Pfx P₀ c Ok Φp)
    (hOk : ∃ m₁ : ℕ, ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → m₁ ≤ m → Ok S D)
    (hsupp : ∀ S, SOk P₀ c S → ∀ h, S.Φ ∅ h = 0)
    (mΦ : ∀ S, SOk P₀ c S → ∀ m, KQ.MeasT (tor Φp S) m) :
    KQ.D_11O A G14 P₀ c O (tor Φp) :=
  d11_cp O (cut_pf_tail pf hOk hsupp) mΦ

/-- **Lemma D.11** for the torus of Part G. -/
theorem d11_pf (O : Site → Prop) (pf : KQ.Pfx P₀ c Ok Φp)
    (hOk : ∀ S D κ m a, Set10 A G14 P₀ c S D κ m a → Ok S D)
    (hsupp : ∀ S, SOk P₀ c S → ∀ h, S.Φ ∅ h = 0)
    (mΦ : ∀ S, SOk P₀ c S → ∀ m, KQ.MeasT (tor Φp S) m) :
    KQ.D_11O A G14 P₀ c O (tor Φp) :=
  d11_pf_tail O pf ⟨0,fun S D κ m a hs _ => hOk S D κ m a hs⟩ hsupp mΦ
end FH.DT
#print axioms FH.DT.cut_reg
#print axioms FH.DT.d11_pf
