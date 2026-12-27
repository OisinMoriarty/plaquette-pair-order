/-
A difference bound for a prefix potential. The common terms cancel before
taking the majorant. The remaining charge depends only on the changed cells.
-/
import FH.Clip_NP_Lens_Limit
import FH.Cut_Energy
import FH.Rim_Face
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

section
variable {M : PM} {c : Cst} {r : ℝ} {j : ℕ} {U : Pot M}
    {agree : Finset M.Cell → M.Hist → M.Hist → Prop}

theorem change (hc : c.Ok) (h1 : 1 ≤ r) (hU : FH.C.C17 c r j U)
    (hp : PotOkC agree c r j U) (big : 320 * c.C4 ≤ r)
    (D X : Finset M.Cell) (a b : M.Hist) (G : ML M)
    (eq : ∀ i, Disjoint (U.sup i) D → U.val i a G 0 = U.val i b G 0) :
    ‖U.on X 0 a G - U.on X 0 b G‖ ≤ (D.card : ℝ) / 80 := by
  have h0 := (norm_zero : ‖(0:Fld)‖ = 0).trans_le (del0 hc h1 j).le
  obtain ⟨w,hp₁,hp₂,hs,ht⟩ := maj hc h1 hU (fun i => (hp i).1) D (fun _ => 1)
    (fun _ => zero_le_one)
  unfold Pot.on
  rw [← (Prim.summable_on hc h1 hU hp X h0 a G).tsum_sub
    (Prim.summable_on hc h1 hU hp X h0 b G)]
  have bd : ∑' i, w i ≤ (D.card : ℝ) * (c.C4 / r * 2) := by
    simp only [one_mul] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (CN.Sj_small hc h1 j) (Nat.cast_nonneg _))
  refine (tsum_of_norm_bounded (hs.hasSum.add hs.hasSum) (fun i => ?_)).trans
    ((add_le_add bd bd).trans ?_)
  · split_ifs
    · simpa using add_nonneg (hp₁ i) (hp₁ i)
    by_cases h : Disjoint (U.sup i) D
    · simpa [eq i h] using add_nonneg (hp₁ i) (hp₁ i)
    obtain ⟨h3,h4⟩ := hp₂ i h
    rw [h4,one_mul]
    have z := toR h3 (h0.trans (del_mon hc h1 (hp i).1))
    exact (norm_sub_le _ _).trans (add_le_add (z _ _) (z _ _))
  · have hr : 0 < r := by linarith
    have h : c.C4 / r * 2 + c.C4 / r * 2 ≤ 1/80 := by field_simp; linarith
    rw [← mul_add, div_eq_mul_one_div (D.card : ℝ) 80]
    gcongr

end

open General
open FH.R6.CN (Data)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {hor : Bool} {k : ℕ}
  {a : Ret s.g d J} {b : ℕ → Ret s.g d J} {Y : ℕ → Set ℝ}
  {a' : Ret s.g d J} {Q : Box} {D X : Finset (RC d J)} {G : Finset (MkB d J)}

theorem price320 (hv : s.Valid) : 320 * s.c.C4 ≤ s.q.R₀ := by
  have h : 4 ≤ FH.R6.CN.charge s.c := by
    unfold FH.R6.CN.charge
    have h := one_le_pow₀ (show 1 ≤ 211 * s.c.ϱ by linarith [hv.hc.r.1]) (n:=12)
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right (show 320 ≤ 80 * FH.R6.CN.charge s.c by linarith)
    (by linarith [hv.hc.pos.2.2.2.2])) hv.ho


theorem prefix_cost (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (H : FH.RiskH.Rim.Face Q D a.1 a'.1)
    (X : Finset (RC d J)) (G : Finset (MkB d J)) :
    ‖(s.S d J hor k).1.on X 0 a.1 G - (s.S d J hor k).1.on X 0 a'.1 G‖ ≤
      (D.card : ℝ) / 80 := by
  have p := prior hv hp hor false prev
  refine change (CN.thin_ok hv.hc hv.hA) hv.h1 p.c17 p.pot (price320 hv)
    D X a a' G (fun i hi => ?_)
  have h : (Tail fun _ => (Set.univ : Set ℝ))ᶜ.Countable := by
    refine (Set.countable_empty.mono ?_)
    intro x hx
    exact (hx (Filter.Eventually.of_forall fun _ => Set.mem_univ _)).elim
  exact tendsto_nhds_unique (all_stages hv hp hor prev i _ a (fun _ => a') h
    (Filter.Eventually.of_forall fun _ => H.compare hi) G) tendsto_const_nhds

theorem charge (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i < k, General.Good s i) (H : FH.RiskH.Rim.Face Q D a.1 a'.1)
    (V : CbB d J) (G : Finset (MkB d J)) :
    Marked.energy s k hor V G a.1 ≤ (D.card : ℝ) / 80 + Marked.energy s k hor V G a'.1 := by
  have h := (Complex.re_le_norm _).trans (prefix_cost hv hp hor prev H (cls' V.1) G)
  rw [Complex.sub_re] at h
  exact sub_le_iff_le_add.mp h

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.change
#print axioms FH.RiskH.NP.Rim.charge
