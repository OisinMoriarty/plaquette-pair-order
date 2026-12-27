/-
Exact mark erasure for U.on. The cost is a sum over marked cells alone.
-/
import FH.Marks_Spn
import FH.Plus_Torus
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Prim
open FH.R6 Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

open FH.R6.CN
variable {M : PM} {c : Cst} {R₀ : ℝ} {j : ℕ} {U : Pot M}
    {agree : Finset M.Cell → M.Hist → M.Hist → Prop}

theorem summable_on (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ j U)
    (hp : PotOkC agree c R₀ j U) (X : Finset M.Cell) {y : Fld}
    (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M) :
    Summable fun a => if Disjoint (U.sup a) X then 0 else U.val a ω G y := by
  obtain ⟨b,b0,b1,b2,_⟩ := maj hc h1 hU (fun a => (hp a).1) X (fun _ => 1) fun _ => zero_le_one
  refine Summable.of_norm_bounded b2 fun a => ?_
  split_ifs with h
  · rw [norm_zero]
    exact b0 a
  obtain ⟨h3,h4⟩ := b1 a h
  rw [h4,one_mul]
  exact toR h3 (hy.trans (del_mon hc h1 (hp a).1)) _ _

theorem same_of_absence (hrefl : ∀ X w, agree X w w) (X : Finset M.Cell)
    (ω : M.Hist) (G : ML M) (h : ¬ M.has X G) : Same M agree X (ω,G) (ω,∅) := by
  refine ⟨hrefl _ _,?_⟩
  simp only [Finset.filter_empty]
  exact Finset.filter_eq_empty_iff.mpr fun z hz h' => h ⟨z,hz,h'⟩

theorem on_erase [DecidableEq M.Cell] (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ j U)
    (hp : PotOkC agree c R₀ j U) (hrefl : ∀ X w, agree X w w)
    (X : Finset M.Cell) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : M.Hist) (G : ML M)
    (hG : ∀ z ∈ G, M.mcell z ∈ X) :
    U.on X y ω G = U.on X y ω ∅ - U.on (G.image M.mcell) y ω ∅ := by
  unfold Pot.on
  rw [← (summable_on hc h1 hU hp X hy ω ∅).tsum_sub
    (summable_on hc h1 hU hp (G.image M.mcell) hy ω ∅)]
  refine tsum_congr fun a => ?_
  by_cases h : M.has (U.sup a) G
  · obtain ⟨z,hz,ha⟩ := h
    have h₁ := Finset.not_disjoint_iff.mpr ⟨_,ha,hG z hz⟩
    have h₂ := Finset.not_disjoint_iff.mpr ⟨_,ha,Finset.mem_image_of_mem M.mcell hz⟩
    rw [if_neg h₁,if_neg h₁,if_neg h₂,sub_self]
    exact (hp a).2.2.2.2.2.1 ω G y ⟨z,hz,ha⟩
  · have h₂ : Disjoint (U.sup a) (G.image M.mcell) := by
      apply Finset.disjoint_left.mpr
      rintro z hz h'
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h'
      exact h ⟨u,hu,hz⟩
    rw [if_pos h₂,sub_zero]
    split_ifs
    · rfl
    · exact (hp a).2.2.1 (ω,G) (ω,∅) y (same_of_absence hrefl _ _ _ h)

variable {D : Local} {b : SBas D} {ε κ g : ℝ} {P : Params} {hor : Bool}

theorem erase_cost {U : Pot (pmC d J P hor)}
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ j U)
    (hp : PotOkC agB c R₀ j U) (h4 : 160 * c.C4 ≤ R₀)
    (X : Finset (RC d J)) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) (ω : HB d J)
    (G : Finset (MkB d J)) (hs : Spn (famC (F0B b ε P hor d J κ g)) X G)
    (hG : ∀ z ∈ G, z.cell ∈ X) :
    ‖U.on X y ω G - U.on X y ω ∅‖ ≤ (pmC d J P hor).kE G / (4:ℝ) := by
  have refl : ∀ X w, agB (d:=d) (J:=J) X w w :=
    fun _ _ => ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ => Iff.rfl⟩,fun _ _ => rfl⟩
  letI : DecidableEq (pmC d J P hor).Cell := inferInstanceAs (DecidableEq (RC d J))
  rw [on_erase hc h1 hU hp refl X hy ω G hG,sub_right_comm,sub_self,zero_sub,norm_neg]
  have hh : ((G.image MkB.cell).card : ℝ) ≤ 20 * (pmC d J P hor).kE G := by
    exact_mod_cast spn_card hs
  have r : 0 < R₀ := by linarith
  have h4' : 1 ≤ c.C4 := hc.pos.2.2.2.2
  have ha : 20 * (c.C4 / R₀ * 2) ≤ 1 / (4:ℝ) := by field_simp; linarith
  let Z : Finset (RC d J) := G.image MkB.cell
  refine (on_small hc h1 hU hp Z hy ω ∅).trans ?_
  calc
    _ ≤ 20 * (pmC d J P hor).kE G * (c.C4 / R₀ * 2) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = ((pmC d J P hor).kE G : ℝ) * (20 * (c.C4 / R₀ * 2)) := by ring
    _ ≤ ((pmC d J P hor).kE G : ℝ) * (1 / 4) := by gcongr
    _ = _ := by ring

end FH.RiskH.Prim
#print axioms FH.RiskH.Prim.on_erase
#print axioms FH.RiskH.Prim.erase_cost

