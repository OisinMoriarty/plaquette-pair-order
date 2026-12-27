/- Every fixed witness sequence eventually satisfies all reserves, for arbitrary positive room and shift constants. -/
import FH.I17_Limits
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.T
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
    {Df0 CA q θ : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.BP (ratio)

theorem ready (hy : FixOk Y) (h : FH.U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg)
    (p : 0 < ξ) (k : 0 < κ₀) (e : 0 < ε)
    (f : ∀ᶠ n in atTop, Funded rk Y (cs n) (ws n) (gg n) α L C Z) :
    ∀ᶠ n in atTop, let N := (cs n).D ^ (cs n).P.σ
      Reserve rk Y (cs n) (ws n) (gg n) α L C Z Cb ξ κ₀ N ∧ 4/N^6 ≤ ε := by
  have m {n : ℕ} := (h.sq.old.pri n).same
  have a := h.sq.old.top
  have t : Tendsto (fun n => (cs n).D ^ (cs n).P.σ) atTop atTop := by
    simp_rw [m.2.2.1]
    exact (tendsto_rpow_atTop hy.g11.1).comp a
  filter_upwards [f,a.eventually (Ts17.rates hy),a.eventually_ge_atTop Y.P₀.B,
    t.eventually_ge_atTop 576,t.eventually_ge_atTop (512*C/Y.pst + 1),
    t.eventually_ge_atTop (22/ξ),t.eventually_ge_atTop CA,t.eventually_ge_atTop
      (6*R12.spread (ratio Y.P₀) κ₀ * Grid.factor Y α L Z),t.eventually_ge_atTop (4/ε)]
    with n hn r g l u v b y x
  have s := (h.sq.old.pri n).same
  have d := r _ s
  refine ⟨⟨hn,h.ok n,hy,s,d,?_,?_,l,eventually_cheap d hn.price u,
    enough_room d p v,k,?_,?_⟩,negligible d e x⟩
  · rw [s.2.2.2.2.2.2.2.2.1]
    exact g
  · rw [BP.ratio_same s]
    have w : (256:ℝ) ≤ Y.P₀.K := by exact_mod_cast hy.kk.2.1
    unfold ratio
    nlinarith
  · have z : 0 ≤ (cs n).T := by have := d.d;unfold Case.T TT;positivity
    exact (h.small n).trans (mul_le_mul_of_nonneg_right b z)
  · rw [BP.ratio_same s]
    exact y

#print axioms ready
end FH.I17
