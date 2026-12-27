/-
Toll, part 1. Measurability, mark erasure and the price of one cell for the torus energy, when the
earlier stages are only known on Fine histories (NP.General.Good). Every bound is for Fine ω:
the restricted induction gives no bound of the energy at the other histories.
-/
import FH.Clip_NP_General_Prior
import FH.Cut_Energy
import FH.PC_Gam
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.RiskH.NP.General FH.RiskH.NP.Part Classical
open FH.RiskH.Marked (energy dens countE price160)
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

theorem on_meas (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (hor : Bool) (V : CbB d J) (G : Finset (MkB d J)) :
    Measurable fun ω : chosen s.g d J => ((s.S d J hor k).1).on (cls' V.1) 0 ω.1 G := by
  have pr := General.prior hv hp hor false prev
  unfold Pot.on
  apply meas_tsum
  intro a
  split_ifs
  · exact measurable_const
  · exact (pr.pot a).2.2.2.2.2.2 G 0

theorem dens_meas (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (hor : Bool) (V : CbB d J) (G : Finset (MkB d J)) :
    Measurable fun ω : chosen s.g d J => dens s k hor V G ω.1 :=
  (Real.measurable_exp.comp (Complex.measurable_re.comp
    (on_meas hv prev hp hor V G))).ennreal_ofReal

omit [NeZero J] in
theorem chosen_ms (g : ℝ) : MeasurableSet (chosen g d J) := measurable_subtype_coe (Fine.ms g)

/-- The density with any constant on the other histories is measurable. -/
theorem dens_ext (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (hor : Bool) (V : CbB d J) (G : Finset (MkB d J)) (a : ℝ≥0∞) :
    Measurable fun ω : HB d J => if ω ∈ chosen s.g d J then dens s k hor V G ω else a := by
  refine measurable_of_restrict_of_restrict_compl (chosen_ms s.g) ?_ ?_
  · convert dens_meas hv prev hp hor V G using 2 with ω
    exact if_pos ω.2
  · convert (measurable_const : Measurable fun _ : ((chosen s.g d J)ᶜ : Set (HB d J)) => a)
      using 2 with ω
    exact if_neg ω.2

theorem erase (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    {hor : Bool} {V : CbB d J} {G : Finset (MkB d J)}
    (hs : Spn (s.initial d J hor) (cls' V.1) G)
    (hG : ∀ z ∈ G, z.cell ∈ cls' V.1) {ω : HB d J} (hω : Fine s.g ω.1) :
    energy s k hor V G ω ≤ energy s k hor V ∅ ω + (countE G : ℝ) / 4 := by
  have pr := General.prior hv hp hor false prev
  have hc := thin_ok hv.hc hv.hA
  let U := pot (chosen s.g d J) (s.S d J hor k).1
  let w : (model s.g d J s.P hor).Hist := ⟨ω,hω⟩
  have refl : ∀ X v, agrees (s.M d J hor) (chosen s.g d J) (sees false) X v v :=
    fun _ _ => ⟨fun _ _ _ _ _ => ⟨rfl,fun _ _ => Iff.rfl⟩,fun _ _ => rfl⟩
  have y0 : ‖(0 : FH.C.Fld)‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k := by
    rw [norm_zero]; exact (del0 hc hv.h1 k).le
  letI : DecidableEq (model s.g d J s.P hor).Cell := inferInstanceAs (DecidableEq (RC d J))
  have he := FH.RiskH.Prim.on_erase hc hv.h1 pr.c17 pr.pot refl (cls' V.1) y0 w G hG
  let Z : Finset (RC d J) := G.image MkB.cell
  have small := on_small hc hv.h1 pr.c17 pr.pot Z y0 w ∅
  have card : (Z.card : ℝ) ≤ 20 * countE G := by
    exact_mod_cast FH.RiskH.Prim.spn_card hs
  have r : 0 < s.q.R₀ := by linarith [hv.h1]
  have h4 := price160 hv
  have ha : 20 * (s.c.C4 / s.q.R₀ * 2) ≤ 1 / (4:ℝ) := by field_simp; linarith
  have h1 : 1 ≤ s.c.C4 := hv.hc.pos.2.2.2.2
  have tot : ‖U.on Z 0 w ∅‖ ≤ (countE G : ℝ) / 4 := by
    refine small.trans ?_
    change (Z.card : ℝ) * (s.c.C4 / s.q.R₀ * 2) ≤ _
    calc
      _ ≤ 20 * (countE G : ℝ) * (s.c.C4 / s.q.R₀ * 2) :=
        mul_le_mul_of_nonneg_right card (by positivity)
      _ = (countE G : ℝ) * (20 * (s.c.C4 / s.q.R₀ * 2)) := by ring
      _ ≤ (countE G : ℝ) * (1/4) := by gcongr
      _ = _ := by ring
  have hr := congrArg Complex.re he
  rw [Complex.sub_re] at hr
  have hz := (abs_le.mp ((Complex.abs_re_le_norm _).trans tot)).1
  change (U.on (cls' V.1) 0 w G).re ≤ (U.on (cls' V.1) 0 w ∅).re + _
  linarith [show (U.on Z 0 w ∅).re = (U.on (G.image (model s.g d J s.P hor).mcell) 0 w ∅).re from rfl]

/-- refined cells that make z a cell of the hull -/
def rim (z : Pl d × Fin J) : Finset (RC d J) :=
  Finset.univ.filter fun u => u = (z,none) ∨ ∃ i : Fin 3, u = (z,some i) ∨ ∃ z', nxt z' i = z ∧ u = (z',some i)

theorem hul_rim {X : Finset (RC d J)} {z : Pl d × Fin J} (h : z ∈ hul X) :
    ¬ Disjoint X (rim z) := by
  have q := (Finset.mem_filter.mp h).2
  rw [Finset.not_disjoint_iff]
  rcases q with q|⟨i,q|⟨z',e,q⟩⟩
  · exact ⟨_,q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inl rfl⟩⟩
  · exact ⟨_,q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨i,.inl rfl⟩⟩⟩
  · exact ⟨_,q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,.inr ⟨i,.inr ⟨z',e,rfl⟩⟩⟩⟩

theorem rim_card (z : Pl d × Fin J) : (rim z).card ≤ 7 := by
  haveI : Nonempty (Pl d × Fin J) := ⟨z⟩
  haveI : Nonempty (Sl d × Fin J) := ⟨z⟩
  let pre : Fin 3 → Pl d × Fin J := fun i => Function.invFun (fun z => nxt z i) z
  have sub : rim z ⊆ {(z,none)} ∪ (Finset.univ.image fun i : Fin 3 => ((z,some i) : RC d J)) ∪
      Finset.univ.image fun i : Fin 3 => ((pre i,some i) : RC d J) := by
    intro u hu
    simp only [Finset.mem_union,Finset.mem_singleton,Finset.mem_image,Finset.mem_univ,true_and]
    rcases (Finset.mem_filter.mp hu).2 with e|⟨i,e|⟨z',e,e'⟩⟩
    · exact .inl (.inl e)
    · exact .inl (.inr ⟨i,e.symm⟩)
    · refine .inr ⟨i,?_⟩
      have : pre i = z' := by
        subst e; exact Function.leftInverse_invFun (FH.PC.nxt_inj d J i) z'
      rw [this,e']
  refine (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans ?_)
  have a := Finset.card_union_le ({(z,none)} : Finset (RC d J))
    (Finset.univ.image fun i : Fin 3 => ((z,some i) : RC d J))
  have b := Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin 3 => ((z,some i) : RC d J))
  have c := Finset.card_image_le (s:=Finset.univ) (f:=fun i : Fin 3 => ((pre i,some i) : RC d J))
  simp only [Finset.card_univ,Fintype.card_fin,Finset.card_singleton] at a b c
  omega

/-- The energy of all supports of the torus potential whose hull contains z. Any marks. -/
theorem cell (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (hp : s.Period k d J)
    (hor : Bool) (z : Pl d × Fin J) {ω : HB d J} (hω : Fine s.g ω.1) (G : Finset (MkB d J)) :
    (Summable fun a : (s.S d J hor k).1.ι =>
      if z ∈ hul ((s.S d J hor k).1.sup a) then ‖(s.S d J hor k).1.val a ω G 0‖ else 0) ∧
    (∑' a : (s.S d J hor k).1.ι,
      if z ∈ hul ((s.S d J hor k).1.sup a) then ‖(s.S d J hor k).1.val a ω G 0‖ else 0) ≤ 7/80 := by
  have pr := General.prior hv hp hor false prev
  have hc := thin_ok hv.hc hv.hA
  obtain ⟨b,b0,b1,b2,b3⟩ := maj hc hv.h1 pr.c17 (fun a => (pr.pot a).1) (rim z) (fun _ => 1)
    fun _ => zero_le_one
  let w : (model s.g d J s.P hor).Hist := ⟨ω,hω⟩
  have y0 : ‖(0 : FH.C.Fld)‖ ≤ (thin s.c (s.A+1)).del s.q.R₀ k := by
    rw [norm_zero]; exact (del0 hc hv.h1 k).le
  have le : ∀ a, (if z ∈ hul ((s.S d J hor k).1.sup a) then
      ‖(s.S d J hor k).1.val a ω G 0‖ else 0) ≤ b a := fun a => by
    split_ifs with h
    · obtain ⟨h3,h4⟩ := b1 a (hul_rim h)
      rw [h4,one_mul]
      exact toR h3 (y0.trans (del_mon hc hv.h1 (pr.pot a).1)) w G
    · exact b0 a
  have nn : ∀ a, 0 ≤ (if z ∈ hul ((s.S d J hor k).1.sup a) then
      ‖(s.S d J hor k).1.val a ω G 0‖ else 0) := fun a => by split_ifs <;> positivity
  have sm := Summable.of_nonneg_of_le nn le b2
  refine ⟨sm,(sm.tsum_le_tsum le b2).trans (b3.trans ?_)⟩
  simp only [one_mul]
  have S := Sj_small hc hv.h1 k
  change _ ≤ s.c.C4 / s.q.R₀ * 2 at S
  have r : 0 < s.q.R₀ := by linarith [hv.h1]
  have h4 := price160 hv
  have ha : s.c.C4 / s.q.R₀ * 2 ≤ 1/80 := by field_simp; linarith
  have hk : ((rim z).card : ℝ) ≤ 7 := by exact_mod_cast rim_card z
  have s0 : 0 ≤ ∑ i ∈ Finset.range k, xj (thin s.c (s.A+1)) s.q.R₀ i :=
    Finset.sum_nonneg fun i _ => xj0 hc hv.h1 i
  calc _ ≤ 7 * ∑ i ∈ Finset.range k, xj (thin s.c (s.A+1)) s.q.R₀ i :=
        mul_le_mul_of_nonneg_right hk s0
    _ ≤ 7 * (1/80) := by linarith
    _ = _ := by norm_num

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.dens_meas
#print axioms FH.RiskH.NP.Toll.erase
#print axioms FH.RiskH.NP.Toll.cell
