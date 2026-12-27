/-
A planar prefix term equals the sum over its torus fibre at EVERY torus
history that matches the shown word weakly: same letters in the window,
and the same free events among those lying wholly in the window. A free
move with only one end in the window may be present in the torus history,
although the shown history has a prescribed unit in its place.
-/
import FH.Clip_Read
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Edge
open FH.R6 FH.RiskH.General Classical
open FH.R6.CN (Data cx_zero)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
variable {Z : Finset Cell} {h : History} {ω η : HB d J}

def Look (Z : Finset Cell) (h : History) (ω : HB d J) : Prop :=
  ∀ z ∈ Z, ∀ t ∈ cellTime z.2,
    vl ω.1 (tp d z.1) t = wordAt h.w h.acts t z.1 ∧
    ∀ e : EvT d, (∃ u ∈ uo (.inl e : Ac d), u.1 = tp d z.1) →
      (∀ u ∈ uo (.inl e : Ac d), ∃ x, (x,⌊t⌋) ∈ Z ∧ tp d x = u.1) →
      ((t,.inl e) ∈ acs ω.1 ↔ isEv Z h t e)

omit [NeZero J] in
theorem Look.of_show (s : Shw Z h ω) : Look Z h ω :=
  fun z hz t ht => ⟨(s z hz t ht).1,fun e he _ => (s z hz t ht).2 (.inl e) he⟩

/-- weak matching determines all that a potential with hull in `Z` reads -/
theorem Look.agree {X : Finset (RC d J)} (hZ : ∀ z ∈ Z, 0 ≤ z.2 ∧ z.2 < J)
    (hX : hul X ⊆ Z.image fun z => (tp d z.1,PA.tj J z.2))
    (a : Look Z h ω) (b : Look Z h η) : ag X ω η := by
  have pull {x : Pl d} {t : ℝ} (h0 : 0 ≤ t) (h1 : t < J)
      (hm : (x,PA.tj J ⌊t⌋) ∈ hul X) : ∃ y, (y,⌊t⌋) ∈ Z ∧ tp d y = x := by
    obtain ⟨z,hz,e⟩ := Finset.mem_image.mp (hX hm)
    have f1 : ⌊t⌋ < (J:ℤ) := Int.floor_lt.mpr (by exact_mod_cast h1)
    have e2 : z.2 = ⌊t⌋ := PB.tj_inj (hZ z hz) ⟨Int.floor_nonneg.mpr h0,f1⟩
      (congrArg Prod.snd e)
    exact ⟨z.1,by rw [← e2]; exact hz,congrArg Prod.fst e⟩
  have here (t : ℝ) : t ∈ cellTime ⌊t⌋ := ⟨Int.floor_le t,Int.lt_floor_add_one t⟩
  constructor
  · intro x t h0 h1 hc
    obtain ⟨y,hy,rfl⟩ := pull h0.le h1 (Inset.hul_cell hc)
    refine ⟨(a _ hy t (here t)).1.trans (b _ hy t (here t)).1.symm,?_⟩
    intro c f hi hu
    cases c with
    | inr p =>
      have no : ∀ (ν : HB d J), (t,(.inr p : Ac d)) ∉ acs ν.1 := fun ν hm => by
        obtain ⟨_,q⟩ := free_of hm f
        cases q
      exact iff_of_false (no ω) (no η)
    | inl e =>
      have w := fun u hu => pull h0.le h1 (hi u hu)
      exact ((a _ hy t (here t)).2 e hu w).trans ((b _ hy t (here t)).2 e hu w).symm
  · intro x hc
    have jp : (0:ℝ) < J := dpos
    obtain ⟨y,hy,rfl⟩ := pull le_rfl jp (Inset.hul_cell hc)
    have init (ν : HB d J) : vl ν.1 (tp d y) 0 = ν.1.1.2.1 (tp d y) :=
      vl_none fun j hj => absurd (ν.2.tm j).1 (not_lt.2 hj)
    rw [← init,← init]
    exact (a _ hy 0 (here 0)).1.trans (b _ hy 0 (here 0)).1.symm

variable {s : Data} {k : ℕ}

theorem no_marks (Z : Finset Cell) (x : Site) (i : ℤ) :
    FH.R6.mrX d J Z (FH.R6.mkS x i []) = ∅ := by
  simp [FH.R6.mrX,FH.R6.mkS]

/-- **the fibre sum at a weakly matching history** -/
theorem fibre (hv : s.Valid) (hp : s.Period k d J)
    (prev : ∀ j < k, General.Good s j) {X : Finset Cell} (hf : fits d J X)
    (pin : ¬ (s.g = 0 ∧ pinIn X h))
    (ex : ∃ ν : HB d J, Shw (shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X)) ν)
    (a : Look (shiftCells (sA d X) (sT J X) X) (h.shift (sA d X) (sT J X)) ω) :
    s.Φ k X h [] = ∑' i : (s.S d J FHG.Fld.zero.hor k).1.ι,
      if hul (d:=d) (J:=J) ((s.S d J FHG.Fld.zero.hor k).1.sup i) = img d J X then
        ((s.S d J FHG.Fld.zero.hor k).1.val i ω ∅ 0).re else 0 := by
  rw [← hv.rep k d J hp]
  unfold Data.ΦT FH.R6.prefTB FH.R6.valB
  rw [if_neg pin,if_pos hf,dif_pos ex,no_marks,cx_zero]
  refine tsum_congr fun i => ?_
  split_ifs with e
  · obtain ⟨ν,hn,g⟩ := Inset.witness hf ex.choose_spec e
    have hh : ag ((s.S d J FHG.Fld.zero.hor k).1.sup i) ω ex.choose :=
      Look.agree (fun z hz => (hf.2 z hz).2) e.le a (Look.of_show ex.choose_spec)
    rw [val hv hp _ prev hn i (Inset_weak g),
      ← val hv hp _ prev hn i (ag.trans hh (Inset_weak g))]
  · rfl

end FH.RiskH.Edge
#print axioms FH.RiskH.Edge.Look.agree
#print axioms FH.RiskH.Edge.fibre
