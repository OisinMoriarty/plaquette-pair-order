/-
The actual prefix can independently choose any two witnesses. Their
words agree off a finite set in a neighbourhood of every tested point,
so both one-sided limits agree with the correct time convention.
-/
import FH.P84S_Patch
import FH.SY_Time
open FH.PA FH.PB FH.R6 Filter Topology
noncomputable section
namespace FH.P84S
variable {X : Finset Cell} {h : History} {x : Site} {t : ℝ}

lemma reads.near (p : reads X (x,t)) : ∀ᶠ s in 𝓝 t, (x,⌊s⌋) ∈ X := by
  have lo := Int.floor_le t
  have hi := Int.lt_floor_add_one t
  by_cases e : Int.fract t = 0
  · have low : (⌊t⌋:ℝ) - 1 < t := by linarith
    filter_upwards [eventually_gt_nhds low,eventually_lt_nhds hi] with s a b
    rcases le_or_gt (⌊t⌋:ℝ) s with g|g
    · rw [Int.floor_eq_iff.mpr ⟨g,b⟩]
      exact p.1
    · have f : ⌊s⌋ = ⌊t⌋ - 1 := by
        rw [Int.floor_eq_iff]
        push_cast
        constructor <;> linarith
      rw [f]
      exact p.2 e
  · have l : (⌊t⌋:ℝ) < t := lo.lt_of_ne fun g => e (sub_eq_zero.mpr g.symm)
    filter_upwards [eventually_gt_nhds l,eventually_lt_nhds hi] with s a b
    rw [Int.floor_eq_iff.mpr ⟨a.le,b⟩]
    exact p.1

theorem Dir.view_reads (r : Dir) (d J : ℕ) (X : Finset Cell) (p : Site × ℝ) :
    reads (window d J (X.image r.cell)) ((r.centred d J X).point p) ↔
      reads (window d J X) p := by
  let q := (p.1 - sA d X,p.2 - (sT J X : ℝ))
  have e : shiftP (sA d X) (sT J X) q = p := by
    simp [q,shiftP,Prod.fst_sub,Prod.snd_sub]
  rw [← e,r.shifted_point,reads_shift,reads_shift,r.reads_iff]

variable {d J : ℕ} [NeZero d] [NeZero J] {S : Finset (RC d J)}
    {ω ν : HB d J}

omit [NeZero J] in
lemma reads.words (p : reads X (x,t)) (hw : Shw X h ω) :
    ∀ᶠ s in 𝓝 t, vl ω.1 (tp d x) s = wordAt h.w h.acts s x :=
  p.near.mono fun s hs => (hw _ hs s ⟨Int.floor_le s,Int.lt_floor_add_one s⟩).1

omit [NeZero J] in
lemma reads.acts (p : reads X (x,t)) (hw : Shw X h ω) (a : Ac d)
    (ha : (tu a (tp d x)).isSome = true) : (t,a) ∈ acs ω.1 ↔ Occ X h t a :=
  (hw _ p.1 t ⟨Int.floor_le t,Int.lt_floor_add_one t⟩).2 _ (at_iff.mp ha)

theorem read_cell (c : FH.CY.Chart S X) {z : Pl d} (hz : cellR (z,t) ∈ S)
    (h0 : 0 ≤ t) (hJ : t < J) : reads X (lift z,t) := by
  have h : cellR (tp d (lift z),t) ∈ S := by rwa [tp_lift]
  have hu := FH.SY.hul_cell h
  have f : ⌊t⌋ < J := Int.floor_lt.mpr (by exact_mod_cast hJ)
  have b : (lift z,⌊t⌋) ∈ X := c.lift hu
    ⟨Nat.cast_nonneg _,Int.ofNat_le.mpr z.1.isLt.le,Nat.cast_nonneg _,
      Int.ofNat_le.mpr z.2.isLt.le,Int.floor_nonneg.mpr h0,f.le⟩
  refine ⟨b,fun hi => ?_⟩
  have h' : ((tp d (lift z),tj J (⌊t⌋-1)), some 2) ∈ S := by
    simpa only [cellR,show Int.fract t = 0 from hi,if_true] using h
  have g : 1 ≤ ⌊t⌋ := (c.range _ b).2.2.2.2.1
  change (lift z,⌊t⌋-1) ∈ X
  exact c.lift (FH.SY.hul_self h')
    ⟨Nat.cast_nonneg _,Int.ofNat_le.mpr z.1.isLt.le,Nat.cast_nonneg _,
      Int.ofNat_le.mpr z.2.isLt.le,by omega,by omega⟩

namespace Dir
variable (r : Dir)

theorem patch (hs : r.safe h)
    (p : reads (window d J X) (x,t)) (hw : shows d J X h ω)
    (hv : shows d J (X.image r.cell) (r.hist h) ν) :
    (r.centred d J X).Patch (tp d x) t ω.1 ν.1 := by
  let m := r.centred d J X
  have q : reads (window d J (X.image r.cell)) (m.site x,m.t.real t) :=
    (r.view_reads d J X (x,t)).mpr p
  constructor
  · apply Motion.ends_of_near (ω:=ω) (ω':=ν)
    filter_upwards [p.words hw, (m.t.cont.tendsto t).eventually (q.words hv),
      avoid_times t (sT J X) (h.acts.map Timed.t)] with u hx hy ha
    intro ne
    rw [Motion.pl_tp]
    exact hy.trans ((r.word_view d J X hs (x,u) (fun _ => ha ne)).trans hx.symm)
  · intro a ha
    have hb := m.at_ac.mpr ha
    rw [m.pl_tp] at hb
    exact (p.acts hw _ ha).trans (((r.views d J X hs).occ).symm.trans (q.acts hv _ hb).symm)

theorem chosen (hs : r.safe h) (M : FHG.Marks)
    (c : FH.CY.Chart S (window d J X))
    (c' : FH.CY.Chart (S.image (r.centred d J X).rc) (window d J (X.image r.cell)))
    (hw : shows d J X h ω) (hv : shows d J (X.image r.cell) (r.hist h) ν) :
    (r.centred d J X).HR S (ω, selected d J X M)
      (ν, selected d J (X.image r.cell) (M.map r.point)) := by
  refine ⟨?_,r.same_selected M c c',Installed.selected _ _ _,Installed.selected _ _ _⟩
  intro z t h0 hJ _ _ hz
  simpa only [tp_lift] using r.patch hs (read_cell c hz h0.le hJ) hw hv

theorem chosen_fibre (hd : 16 ≤ d) (hJ : 16 ≤ J) (hs : r.safe h) (M : FHG.Marks)
    (fx : fits d J X) (fy : fits d J (X.image r.cell))
    (hw : shows d J X h ω) (hv : shows d J (X.image r.cell) (r.hist h) ν)
    (he : hul S = img d J X) :
    (r.centred d J X).HR S (ω, selected d J X M)
      (ν, selected d J (X.image r.cell) (M.map r.point)) :=
  r.chosen hs M (FH.CY.chart fx he hd hJ) (FH.CY.chart fy ((r.fibres d J X S).mpr he) hd hJ) hw hv
end Dir
end FH.P84S
#print axioms FH.P84S.read_cell
#print axioms FH.P84S.Dir.patch
#print axioms FH.P84S.Dir.chosen_fibre
