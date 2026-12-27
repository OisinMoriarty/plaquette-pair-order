/-
FH.Fp21_Sides. Rounding and mesh selection for the auxiliary rectangles.
-/
import FH.Fp21_Field
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}
variable {α β σ x m y : ℝ} {ss uu : ℕ → ℝ}

def Fraction (cs : ℕ → Case) (a : ℝ) (ss : ℕ → ℝ) :=
  ∀ᶠ n in atTop, |ss n - a*(cs n).D| ≤ 128

theorem Fraction.bounds (h : Fraction cs a ss) (ht : Tendsto (fun n => (cs n).D) atTop atTop)
    (ha : 0 < a) : ∀ᶠ n in atTop, a/2*(cs n).D ≤ ss n ∧ ss n ≤ 2*a*(cs n).D := by
  filter_upwards [h,(ht.const_mul_atTop ha).eventually_ge_atTop 256] with n h1 h2
  rw [abs_le] at h1
  exact ⟨by linarith,by linarith⟩

theorem Fraction.top (h : Fraction cs a ss) (ht : Tendsto (fun n => (cs n).D) atTop atTop)
    (ha : 0 < a) : Tendsto ss atTop atTop :=
  tendsto_atTop_mono' _ (show (fun n => a/2*(cs n).D) ≤ᶠ[atTop] ss from
    (h.bounds ht ha).mono fun _ h => h.1) (ht.const_mul_atTop (by positivity))

theorem Small.down (hy : FixOk Y) (sm : Small Y z a) (hb : 0 < β) (hl : β ≤ a) :
    Small Y z β := by
  have hn := (θ_pos hy).le.trans hy.g12.2.2.le
  exact ⟨hb,by linarith [sm.2.1],sm.2.2.trans
    (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hn))⟩

def tile (a D : ℝ) := Lof (a*D)
theorem rounded (ht : Tendsto (fun n => (cs n).D) atTop atTop) (ha : 0 < a) :
    Fraction cs a (fun n => tile a (cs n).D) := by
  filter_upwards [ht.eventually_ge_atTop 0] with n h
  exact Lof_near (mul_nonneg ha.le h)

theorem room (ha : 0 < a) (he : 0 < ε) (hm : 0 < M) :
    ∃ β : ℝ, 0 < β ∧ β ≤ a ∧
    ∀ D s u : ℝ, 0 < D → a/2*D ≤ s → u ≤ 2*β*D →
      u ≤ s/32 ∧ 192*M*(u/s) ≤ ε/2 := by
  let β := min (a/128) (ε*a/(1536*M))
  have hp : 0 < β := by unfold β; positivity
  have h1 : β ≤ a/128 := min_le_left _ _
  have h2 : β * (1536*M) ≤ ε*a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨β,hp,by linarith,?_⟩
  intro D s u hd hs hu
  have hsp := (show 0 < a/2*D by positivity).trans_le hs
  constructor
  · linarith [mul_le_mul_of_nonneg_right h1 hd.le]
  rw [←mul_div_assoc,div_le_iff₀ hsp]
  linarith only [mul_le_mul_of_nonneg_left hu hm.le,
    mul_le_mul_of_nonneg_right h2 hd.le,mul_le_mul_of_nonneg_left hs he.le]

#print axioms room
end FH.Fp21
