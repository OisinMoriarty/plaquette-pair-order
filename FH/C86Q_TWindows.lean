/-
C86Q_TWindows. `C86Q_Windows` at the retained histories Ts = chosen 0 d J:
the corrections `corr` are additive in the interval, and their variation is
bounded by (H12) at T.
-/
import FH.C86Q_TEvents
import FH.C86Q_Wire

open MeasureTheory Filter FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.C86Q.TT
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
  (q : Couplings b ε hor d) (h₂ : 2 ≤ d)

/-- `C86Q.AllMoments` at the retained histories -/
def AllMom (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {T' E : Type} [Fintype T'] [Fintype E] (r : Readout J T') (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ),
    Interface.Probes b ε hor d J r ρ τ 8 → MomP b ε P hor d J c R₀ r ρ τ N

/-- `C86Q.Located` at the retained histories (`RQ.locatedT`) -/
def LocT (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] (q : Couplings b ε hor d) (h₂ : 2 ≤ d) (P : Params) (J : ℕ) [NeZero J]
    (c : Cst) (R₀ : ℝ) (N : ℕ) : Prop :=
  ∀ {E : Type} [Fintype E] (F : Wins d E) (k : Fin J) (e : E), 0 ≤ F.lo e → F.hi e ≤ 1 →
    ∀ a, cel (F.li e) k ∉ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a →
      ∀ γ ∈ Ts d J, ∀ G (u : Slot (C86Z.Coord Empty (Pl d) E)), (∃ j, u j = some (.inr e)) →
        (Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).val a γ G u = 0

section additive
variable (he : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
include he hm

theorem real_corr (hD : D.Good) (k : ℕ) (s t : ℝ) (ch : Fin 3) (i : Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    (raw b ε P hor d J c R₀ N (win q h₂ k s t ch i) (meets b ε P hor d J c R₀ N Finset.univ) γ ∅).1 () 0 =
      corr P J c R₀ N q h₂ k s t ch i γ :=
  raw_eq hD he (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) (fun _ => win_le q h₂ hD ..) (win_mm q h₂ ..) (fun _ => win_mm q h₂ ..))) _ _ hγ _

theorem corr_add (hD : D.Good) (k : ℕ) {s m t : ℝ} (h1 : s ≤ m) (h2 : m ≤ t) (ch : Fin 3) (i : Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    corr P J c R₀ N q h₂ k s t ch i γ = corr P J c R₀ N q h₂ k s m ch i γ + corr P J c R₀ N q h₂ k m t ch i γ := by
  have hb (x : Bool) := (show ((∀ u a, |((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).o u a| ≤ 2) ∧
      ∀ u v, |((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).w u v| ≤ 2 * (1 + (v.1.deg : ℝ))) from by
    cases x
    · exact win_le q h₂ hD k s m ch i
    · exact win_le q h₂ hD k m t ch i)
  have hb' (x : Bool) : (∀ a, Measurable fun u => ((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).o u a) ∧
      ∀ v, Measurable fun u => ((if x then win q h₂ k m t ch i else win q h₂ k s m ch i) : Slope b ε hor d).w u v := by
    cases x
    · exact win_mm q h₂ k s m ch i
    · exact win_mm q h₂ k m t ch i
  have := resp_sum hD (win_split q h₂ k h1 h2 ch i) he
    (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) hb (win_mm q h₂ ..) hb'))
    (hm _ _ _ (rel_probes _ _ (by simp) (win_le q h₂ hD ..) (fun _ => win_le q h₂ hD ..) (win_mm q h₂ ..) (fun _ => win_mm q h₂ ..)))
    (meets b ε P hor d J c R₀ N Finset.univ) γ hγ ∅
  unfold corr
  rw [this, Fintype.sum_bool, add_comm]
  rfl
end additive

/-- a leg on the torus is a leg at the cell of the probe -/
theorem leg_cell (hloc : LocT b ε hor d q h₂ P J c R₀ N) {E : Type} [Fintype E] (F : Wins d E) (k : Fin J) (e : E)
    (h0 : 0 ≤ F.lo e) (h1 : F.hi e ≤ 1) (γ : HB d J) (hγ : γ ∈ Ts d J) (G) (u) (hu : ∃ j, u j = some (.inr e)) :
    ((Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).on Finset.univ γ G) u =
      ((Interface.potN b ε P hor d J c R₀ (noRead J) (F.O q h₂ k) (F.V q h₂ k) N).on {cel (F.li e) k} γ G) u := by
  unfold PotJ.on PotJ.read sumJ
  refine tsum_congr fun a => ?_
  by_cases hz : cel (F.li e) k ∈ (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.sup a
  · beta_reduce
    rw [if_neg (Finset.not_disjoint_iff.mpr ⟨_,hz,Finset.mem_univ _⟩),
      if_neg (Finset.not_disjoint_iff.mpr ⟨_,hz,Finset.mem_singleton_self _⟩)]
  · have h := hloc F k e h0 h1 a hz γ hγ G u hu
    beta_reduce
    split_ifs <;> first | rfl | exact h | exact h.symm

theorem short (hD : D.Good) (he : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
    (hloc : LocT b ε hor d q h₂ P J c R₀ N) {Cs δ₀ : ℝ} (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
    {k : ℕ} (hk : k < J) (i : Link d) (γ : HB d J) (hγ : γ ∈ Ts d J) :
    Short (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (HR.varpi Cs (1/2) c.ν δ₀ R₀) := by
  intro s t hs hst ht hh n x x0 xn hx
  have mono : ∀ i j, i ≤ j → j ≤ n → x i ≤ x j := by
    intro i j hij
    induction hij with
    | refl => exact fun _ => le_rfl
    | step _ ih => exact fun h => (ih (by omega)).trans (hx _ (by omega))
  have lo : ∀ m ≤ n, 0 ≤ x m := fun m hm => hs.trans (x0 ▸ mono 0 m (by omega) hm)
  have up : ∀ m ≤ n, x m ≤ 1 := fun m hm => (mono m n hm le_rfl).trans (xn ▸ ht)
  refine le_trans (le_of_eq ?_) ((?_ : ∑ e : Fin n × Fin 3, ‖(((Interface.potN b ε P hor d J c R₀ (noRead J)
    ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on {cel i ⟨k,hk⟩} γ ∅) (one e))‖ ≤ _).trans
      (h9 k hk i s t hs hst ht hh n x x0 xn hx γ hγ ∅ (cel i ⟨k,hk⟩)))
  · rw [← Fin.sum_univ_eq_sum_range (fun m => gap (fun ch u => corr P J c R₀ N q h₂ k 0 u ch i γ) (x m) (x (m+1))), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun ch _ => ?_
    have e1 := leg_cell q h₂ hloc (Wins.vary n x i) ⟨k,hk⟩ (m,ch) (lo m m.isLt.le) (up (m+1) m.isLt) γ hγ ∅ (one (m,ch)) ⟨0, by simp [one]⟩
    have e2 := leg_imag (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 (wins_carry q h₂ (Wins.vary n x i) k (m,ch))
      (meets b ε P hor d J c R₀ N Finset.univ) γ ∅
    rw [← on_fibre] at e2
    have e3 := e1.symm.trans e2
    rw [show ‖(((Interface.potN b ε P hor d J c R₀ (noRead J) ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on
      {cel i ⟨k,hk⟩} γ ∅) (one (m,ch)))‖ = _ from congrArg norm e3, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    change |corr P J c R₀ N q h₂ k 0 (x (m+1)) ch i γ - corr P J c R₀ N q h₂ k 0 (x m) ch i γ| = |corr P J c R₀ N q h₂ k (x m) (x (m+1)) ch i γ|
    rw [corr_add q h₂ he hm hD k (lo m m.isLt.le) (hx m m.isLt) ch i γ hγ, add_sub_cancel_left]
  · unfold Interface.oneEvent
    exact Finset.single_le_sum (f := fun s : Fin 4 => ∑ e : Fin n × Fin 3, ‖((Interface.potN b ε P hor d J c R₀ (noRead J)
      ((Wins.vary n x i).O q h₂ k) ((Wins.vary n x i).V q h₂ k) N).on {cel i ⟨k,hk⟩} γ ∅) (Function.update Slot.vacant s (some (.inr e)))‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ 0)

#print axioms corr_add
#print axioms short
end FH.C86Q.TT
