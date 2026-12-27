/-
A small absolute budget on the parent box. Use the actual stage
potential on all histories, including arbitrary canonical exteriors.
-/
import FH.Window_Decay
import FH.Trials_Reduce
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

def err (s : Data) (k : ℕ) : ℝ := (2 * s.R k) ^ 3 / 2 / s.q.R₀ ^ 178

theorem err_pos (hv : s.Valid) : 0 < err s k := by
  have h0 := Rj0 hv.hc hv.h1 k
  have hr : 0 < s.R k := h0
  have hq : 0 < s.q.R₀ := by linarith [hv.h1]
  unfold err
  positivity

theorem tor_cells {M : PM} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
    {U : Pot M} (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ j U)
    (hp : PotOkC agree c R₀ j U) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) :
    ‖U.on X 0 ω G‖ ≤ X.card * (c.C4 / R₀ * 2 / R₀ ^ 178) := by
  have hy : ‖(0:Fld)‖ ≤ c.del R₀ j := by rw [norm_zero]; exact (del0 hc h1 _).le
  obtain ⟨b,b0,b1,b2,b3⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  have le : ∀ a, ‖(if Disjoint (U.sup a) X then 0 else U.val a ω G 0)‖ ≤ b a := fun a => by
    split_ifs with h
    · rw [norm_zero]; exact b0 a
    · obtain ⟨h3,h4⟩ := b1 a h
      rw [h4,one_mul]
      exact toR h3 (hy.trans (del_mon hc h1 (hp a).1)) _ _
  refine (tsum_of_norm_bounded b2.hasSum le).trans (b3.trans ?_)
  simp only [one_mul]
  exact mul_le_mul_of_nonneg_left (base hc h1 j) (Nat.cast_nonneg _)

theorem tor (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hp : s.Period k d J)
    (h : Input s k hor V e G x ρ) (ω : HB d J) (G' : Finset (MkB d J)) :
    |energy s k hor V G' ω| ≤ err s k := by
  have pr := hv.prior hp hor prev
  have md := (hv.base k d J hor hp).1
  have hs := hv.volume V.1 ((hv.he k).ge.trans h.lo)
  obtain ⟨a,ha⟩ := cls_in_ball (d:=d) (J:=J) V.2.1 hs
  have hc : ((cls' (d:=d) (J:=J) V.1).card : ℝ) ≤ s.c.Cv * V.1.s ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card ha)).trans (md.geo.ball_card a _ (by linarith))
  have ht := tor_cells (thin_ok hv.hc hv.hA) hv.h1 pr.c17 pr.pot (cls' V.1) ω G'
  have c4 : 1 ≤ s.c.C4 := hv.hc.pos.2.2.2.2
  have hq : 0 < s.q.R₀ := by linarith [hv.h1]
  have hcost : s.c.Cv * (s.c.C4 / s.q.R₀ * 2) ≤ 1 / 2 := by
    field_simp
    linarith [hv.ht]
  unfold energy
  refine (Complex.abs_re_le_norm _).trans (ht.trans ?_)
  change ((cls' (d:=d) (J:=J) V.1).card : ℝ) * (s.c.C4 / s.q.R₀ * 2 / s.q.R₀ ^ 178) ≤ _
  have hn : 0 ≤ s.c.C4 := by linarith
  calc
    _ ≤ s.c.Cv * V.1.s ^ 3 * (s.c.C4 / s.q.R₀ * 2 / s.q.R₀ ^ 178) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = V.1.s ^ 3 * (s.c.Cv * (s.c.C4 / s.q.R₀ * 2)) / s.q.R₀ ^ 178 := by ring
    _ ≤ (2 * s.R k) ^ 3 * (1 / 2) / s.q.R₀ ^ 178 := by
      have h0 : 0 ≤ V.1.s := by linarith
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ V.1.s ^ 3)).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h.hi _) (by norm_num))
    _ = _ := by unfold err; ring

end FH.RiskH.Window
#print axioms FH.RiskH.Window.tor
