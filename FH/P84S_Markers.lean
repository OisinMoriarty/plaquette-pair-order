/-
On a fibre of the actual prefix, the marker filter is equivalent to
checking both cells at integer times and one cell otherwise. The
refined exclusion test therefore transforms exactly, even for
arbitrary lists with repeated or integer marker times.
-/
import FH.P84S_Window
import FH.CY_Chart
import FH.SY_Conn
open FH.PA FH.PB FHG
noncomputable section
namespace FH.P84S

def reads (X : Finset Cell) (p : Site × ℝ) : Prop :=
  (p.1, ⌊p.2⌋) ∈ X ∧ (Int.fract p.2 = 0 → (p.1, ⌊p.2⌋ - 1) ∈ X)

theorem reads_shift (a : Site) (j : ℤ) (X : Finset Cell) (p : Site × ℝ) :
    reads (shiftCells a j X) (shiftP a j p) ↔ reads X p := by
  simp only [reads, shiftP, Int.floor_add_intCast, Int.fract_add_intCast]
  rw [show ⌊p.2⌋ + j - 1 = ⌊p.2⌋ - 1 + j by omega, FH.R6.mem_shift, FH.R6.mem_shift]

theorem Dir.reads_iff (r : Dir) (X : Finset Cell) (p : Site × ℝ) :
    reads (X.image r.cell) (r.point p) ↔ reads X p := by
  cases r with
  | axis b =>
    exact and_congr ((Dir.axis b).cell_mem (z:=(p.1,⌊p.2⌋)))
      (imp_congr Iff.rfl ((Dir.axis b).cell_mem (z:=(p.1,⌊p.2⌋ - 1))))
  | time =>
    have h : Int.fract (-p.2) = 0 ↔ Int.fract p.2 = 0 := by
      simpa only [Sign.real, Int.cast_zero, zero_sub] using (Sign.turn 0).int_iff p.2
    simp only [reads, point, h]
    by_cases hi : Int.fract p.2 = 0
    · have e := sub_eq_zero.mp (show p.2 - (⌊p.2⌋ : ℝ) = 0 from hi)
      have he : ⌊-p.2⌋ = -⌊p.2⌋ := by rw [e, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]
      rw [he, show -⌊p.2⌋ = -(⌊p.2⌋ - 1) - 1 by omega]
      simp only [hi, true_implies]
      have a := Dir.time.cell_mem (X:=X) (z:=(p.1,⌊p.2⌋ - 1))
      have b := Dir.time.cell_mem (X:=X) (z:=(p.1,⌊p.2⌋))
      rw [show -(⌊p.2⌋ - 1) - 1 - 1 = -⌊p.2⌋ - 1 by omega]
      exact (and_congr a b).trans and_comm
    · have hn : ∀ n : ℤ, p.2 ≠ n := fun n e => hi (by rw [e, Int.fract_intCast])
      simp only [hi, false_implies, and_true, floor_neg_nonint hn]
      exact Dir.time.cell_mem (z:=(p.1,⌊p.2⌋))

variable {d J : ℕ} [NeZero d] [NeZero J]

def addr (d J : ℕ) [NeZero d] [NeZero J] (p : Site × ℝ) : RC d J :=
  cellR (tp d p.1,p.2)

/-- Only pointwise incidence of markers with the refined set is relevant. -/
def hit (S : Finset (RC d J)) (G : Finset (MkB d J)) : Prop :=
  ∃ z ∈ G, z.cell ∈ S

theorem hit_iff {S : Finset (RC d J)} {Y : Finset Cell} (c : FH.CY.Chart S Y)
    (M : FHG.Marks) :
    hit S (FH.R6.mrX d J Y M) ↔ ∃ p ∈ M, reads Y p ∧ addr d J p ∈ S := by
  classical
  constructor
  · rintro ⟨z,hz,hS⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    obtain ⟨hp,h0⟩ := List.mem_filter.mp hp
    have h : (p.1,⌊p.2⌋) ∈ Y := of_decide_eq_true h0
    change addr d J p ∈ S at hS
    refine ⟨p,hp,⟨h,fun hi => ?_⟩,hS⟩
    have hm : ((tp d p.1, tj J (⌊p.2⌋ - 1)), some 2) ∈ S := by
      simpa only [addr, cellR, hi, if_true] using hS
    have hu : (tp d p.1, tj J (⌊p.2⌋ - 1)) ∈ hul S := FH.SY.hul_self hm
    obtain ⟨x0,x1,y0,y1,t0,t1⟩ := c.range _ h
    dsimp only at x0 x1 y0 y1 t0 t1
    exact c.lift hu ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
  · rintro ⟨p,hp,⟨h,_⟩,hS⟩
    exact ⟨_,List.mem_toFinset.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hp,
      decide_eq_true h⟩)),hS⟩

abbrev selected (d J : ℕ) [NeZero d] [NeZero J] (X : Finset Cell) (M : FHG.Marks) :=
  FH.R6.mrX d J (window d J X) (FH.R6.mkS (sA d X) (sT J X) M)

abbrev shifted (d J : ℕ) (X : Finset Cell) := shiftP (sA d X) (sT J X)

theorem selected_hit {S : Finset (RC d J)} {X : Finset Cell}
    (c : FH.CY.Chart S (window d J X)) (M : FHG.Marks) :
    hit S (selected d J X M) ↔ ∃ p ∈ M, reads X p ∧ addr d J (shifted d J X p) ∈ S := by
  rw [selected, hit_iff c]
  constructor
  · rintro ⟨p,hp,h0,h1⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hp
    exact ⟨v,hv,(reads_shift _ _ _ v).mp h0,h1⟩
  · rintro ⟨p,hp,h0,h1⟩
    exact ⟨_,List.mem_map_of_mem hp,(reads_shift _ _ _ p).mpr h0,h1⟩

theorem Motion.rc_addr (m : Motion) (p : Site × ℝ) :
    m.rc (addr d J p) = addr d J (m.point p) := by
  simp only [addr, Motion.point, m.rc_cellR, m.pl_tp]

theorem Dir.hit_image (r : Dir) {S : Finset (RC d J)} {X : Finset Cell}
    (c : FH.CY.Chart S (window d J X))
    (c' : FH.CY.Chart (S.image (r.centred d J X).rc) (window d J (X.image r.cell)))
    (M : FHG.Marks) :
    hit (S.image (r.centred d J X).rc) (selected d J (X.image r.cell) (M.map r.point))
      ↔ hit S (selected d J X M) := by
  rw [selected_hit c, selected_hit c']
  have eq (p : Site × ℝ) :
      addr d J (shifted d J (X.image r.cell) (r.point p)) =
        (r.centred d J X).rc (addr d J (shifted d J X p)) := by
    rw [Motion.rc_addr, shifted, shifted, shifted_point]
  constructor
  · rintro ⟨p,hp,h0,h1⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    rw [eq] at h1
    obtain ⟨v,hv,e⟩ := Finset.mem_image.mp h1
    exact ⟨u,hu,(r.reads_iff X u).mp h0,(r.centred d J X).inj_rc e ▸ hv⟩
  · rintro ⟨p,hp,h0,h1⟩
    exact ⟨_,List.mem_map_of_mem hp,(r.reads_iff X p).mpr h0,by rw [eq]; exact Finset.mem_image_of_mem _ h1⟩

/-- (C9) for actual markers, on every fibre of a fitting chart. -/
theorem Dir.has_fibre (r : Dir) {X : Finset Cell} (hd : 16 ≤ d) (hJ : 16 ≤ J)
    (hf : fits d J X) (hf' : fits d J (X.image r.cell))
    {S : Finset (RC d J)} (e : hul S = img d J X)
    (M : FHG.Marks) (P : Params) (hor : Bool) :
    (FH.R6.pmC d J P hor).has (S.image (r.centred d J X).rc : Finset (RC d J))
      (selected d J (X.image r.cell) (M.map r.point)) ↔
      (FH.R6.pmC d J P hor).has S (selected d J X M) :=
  r.hit_image (FH.CY.chart hf e hd hJ) (FH.CY.chart hf' ((r.fibres d J X S).mpr e) hd hJ) M

end FH.P84S
#print axioms FH.P84S.Dir.reads_iff
#print axioms FH.P84S.hit_iff
#print axioms FH.P84S.Dir.hit_image
#print axioms FH.P84S.Dir.has_fibre
