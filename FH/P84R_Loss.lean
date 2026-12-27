/-
The premium of all paid flags which do not fit their assigned cube is at
most a constant times L^2 for each marked slab.
-/
import FH.P84R_Edge
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J ℓ b j : ℕ} {ρ δ : ℝ} {w : World}
    {e : FHG.Flag} {R Fl : List FHG.Flag}

def planes (ℓ : ℕ) : Finset ℝ := {0,(ℓ:ℝ),2*(ℓ:ℝ)}

theorem planes_card (ℓ : ℕ) : (planes ℓ).card ≤ 3 := Finset.card_le_three

theorem axis_fit {ℓ L : ℕ} {z r v y o : ℝ} (hr : 0 ≤ r) (a : 0 ≤ z) (u : z < L)
    (strip : (L:ℝ)-2*ℓ ≤ v) (hv : 0 ≤ v)
    (far : ∀ p ∈ planes ℓ, ¬|z-p| ≤ r+v) (h : |y-(o+z)| ≤ r) :
    o+(which ℓ z:ℝ)*ℓ ≤ y ∧ y ≤ o+(which ℓ z:ℝ)*ℓ+ℓ := by
  have f0 := far 0 (by simp [planes])
  have f1 := far ℓ (by simp [planes])
  have f2 := far (2*ℓ) (by simp [planes])
  rw [abs_le] at h
  rw [abs_le,not_and_or,not_le,not_le] at f0 f1 f2
  have g0 : r+v < z := by rcases f0 with k|k <;> linarith
  have g2 : z < 2*ℓ-(r+v) := by rcases f2 with k|k <;> linarith
  unfold which
  split
  next k =>
    have : z < ℓ-(r+v) := by rcases f1 with k'|k' <;> linarith
    norm_num
    constructor <;> linarith
  next k =>
    have : ℓ+(r+v) < z := by rcases f1 with k'|k' <;> linarith
    norm_num
    constructor <;> linarith

namespace Pick
variable (p : Pick P L J ℓ ρ R)

def rel (δ : ℝ) (e : FHG.Flag) : V3 :=
  (axisOne p.A e.x,axisTwo p.A e.x,axisTime L p.A δ e.x)

theorem fits_of_far {v : ℝ} (hv : 0 ≤ v) (strip : (L:ℝ)-2*ℓ ≤ v) (hr : 0 ≤ e.r)
    (h : Charted L J p.A δ e.x)
    (far : ¬∃ q ∈ planes ℓ, |(p.rel δ e).1-q| ≤ 16*e.r+v ∨ |(p.rel δ e).2.1-q| ≤ 16*e.r+v ∨
      |(p.rel δ e).2.2-q| ≤ 16*e.r+v) : p.fits δ e := by
  push_neg at far
  obtain ⟨⟨a,a'⟩,⟨c,c'⟩,d,d'⟩ := h.coords p.grid
  have r0 : 0 ≤ 16*e.r := by linarith
  intro y hy
  have x1 := axis_fit (o:=xbase p.A) (y:=y.1) r0 a a' strip hv
    (fun q hq => not_le.mpr (far q hq).1) (by
      have : xbase p.A + axisOne p.A e.x = e.x.1 := by unfold axisOne; ring
      rw [this]; exact hy.1)
  have x2 := axis_fit (o:=ybase p.A) (y:=y.2.1) r0 c c' strip hv
    (fun q hq => not_le.mpr (far q hq).2.1) (by
      have : ybase p.A + axisTwo p.A e.x = e.x.2.1 := by unfold axisTwo; ring
      rw [this]; exact hy.2.1)
  have x3 := axis_fit (o:=originTime p.A δ+(slotTime L p.A δ e.x:ℝ)*L) (y:=y.2.2) r0 d d' strip hv
    (fun q hq => not_le.mpr (far q hq).2.2) (by
      have : originTime p.A δ+(slotTime L p.A δ e.x:ℝ)*L + axisTime L p.A δ e.x = e.x.2.2 := by
        unfold axisTime slotTime offset; ring
      rw [this]; exact hy.2.2)
  have m := address_mem L ℓ p.A δ e.x
  rw [show (p.board δ (p.slot δ e)).piece (p.idx δ e) = _ from
    (p.board δ (p.slot δ e)).solid_box m]
  unfold xbase at x1
  unfold ybase at x2
  unfold originTime at x3
  simp only [Box.gset,cube,Box.t1,Set.mem_setOf_eq,Board.site,Board.atTime,axisZ,axisR,board,start,
    address,idx,slot]
  push_cast
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith [x1.1]
  · linarith [x1.2]
  · linarith [x2.1]
  · linarith [x2.2]
  · linarith [x3.1]
  · linarith [x3.2]
end Pick

def edgeCost (b : ℕ) : ℝ := (3+2*(b:ℝ))^(3/2:ℝ) * (9*rampMass.toReal)

theorem edgeCost_nonneg (b) : 0 ≤ edgeCost b := by
  unfold edgeCost; have := ENNReal.toReal_nonneg (a:=rampMass); positivity

namespace Situated
variable {p : Pick w.P w.L w.J (FHGR.ellOf b w.L) w.ρ R} (a : Situated w p δ Fl)

include a in
theorem lost_slot (hb : 0 < b) (s : Scales w) (r1 : 1 ≤ w.r₀) (j : ℕ) :
    premium (bin (p.slot δ) (p.lost δ Fl) j) ≤ edgeCost b * (w.L:ℝ)^2 := by
  let l := bin (p.slot δ) (p.lost δ Fl) j
  have mem : ∀ e ∈ l, e ∈ Fl ∧ ¬p.fits δ e ∧ p.slot δ e = j := fun e h => by
    obtain ⟨h,k⟩ := bin_mem.mp h
    obtain ⟨h,u⟩ := p.mem_lost.mp h
    exact ⟨h,u,k⟩
  have e1 : ∀ e ∈ l, 1 ≤ e.r := fun e h => r1.trans (a.scale e (mem e h).1).1
  have big := p.grid.big
  have small : ∀ e ∈ l, 2*(16*e.r) ≤ (w.L:ℝ) := fun e h => by
    have q := (mul_le_mul_of_nonneg_left (a.scale e (mem e h).1).2 (Nat.cast_nonneg w.P.K)).trans s.rhi
    have t := mul_le_mul_of_nonneg_right big (by linarith [e1 e h] : 0 ≤ e.r)
    have g := p.grid.scale
    have k := p.grid.high
    have z := mul_le_mul_of_nonneg_right big (by linarith [p.grid.long] : 0 ≤ w.ρ)
    linarith [p.grid.long]
  have strip : (w.L:ℝ)-2*(FHGR.ellOf b w.L:ℕ) ≤ 2*(b:ℝ) := by
    have := (ell_bounds hb w.L).2
    have : (w.L:ℝ) ≤ 2*(FHGR.ellOf b w.L:ℕ)+2*b := by exact_mod_cast this.le
    linarith
  have t := edge_premium (L:=w.L) (w:=2*(b:ℝ)) (S:=planes (FHGR.ellOf b w.L)) l (p.rel δ)
    (fun e => 16*e.r) (by positivity) (fun e h => by linarith [e1 e h]) small
    (fun e h => by
      obtain ⟨u,v,x⟩ := (a.chart e (mem e h).1).coords p.grid
      exact ⟨⟨u.1,u.2.le⟩,⟨v.1,v.2.le⟩,⟨x.1,x.2.le⟩⟩)
    (fun e h => by
      by_contra far
      exact (mem e h).2.1 (p.fits_of_far (by positivity) strip (by linarith [e1 e h])
        (a.chart e (mem e h).1) far))
    (by
      have d : l.Pairwise fun e f => Disjoint (Q3 e.x (16*e.r)) (Q3 f.x (16*f.r)) :=
        List.Pairwise.filter _ (List.Pairwise.filter _ a.disj)
      refine List.Pairwise.imp_of_mem ?_ d
      intro e f he hf d
      have se : slotTime w.L p.A δ e.x = j := (mem e he).2.2
      have sf : slotTime w.L p.A δ f.x = j := (mem f hf).2.2
      let c : V3 := (xbase p.A,ybase p.A,originTime p.A δ+(j:ℝ)*w.L)
      have re : ∀ g : FHG.Flag, slotTime w.L p.A δ g.x = j → ∀ y u, y ∈ Q3 (p.rel δ g) u →
          (y.1+c.1,y.2.1+c.2.1,y.2.2+c.2.2) ∈ Q3 g.x u := by
        intro g hg y u hy
        have q3 : axisTime w.L p.A δ g.x = g.x.2.2-(originTime p.A δ+(j:ℝ)*w.L) := by
          unfold axisTime offset
          rw [show level w.L (g.x.2.2-originTime p.A δ) = j from hg]
          ring
        obtain ⟨y1,y2,y3⟩ := hy
        simp only [Pick.rel,axisOne,axisTwo,q3] at y1 y2 y3
        refine ⟨?_,?_,?_⟩ <;> dsimp only [c]
        · convert y1 using 2; ring
        · convert y2 using 2; ring
        · convert y3 using 2; ring
      rw [Set.disjoint_left] at d ⊢
      exact fun y h1 h2 => d (re e se y _ h1) (re f sf y _ h2))
  refine le_trans (List.sum_le_sum (f:=fun e : FHG.Flag => e.r^(3/2:ℝ))
    (g:=fun e => (16*e.r)^(3/2:ℝ)) fun e h =>
      Real.rpow_le_rpow (by linarith [e1 e h]) (by linarith [e1 e h]) (by norm_num)) (t.trans ?_)
  unfold edgeCost
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have c : ((planes (FHGR.ellOf b w.L)).card:ℝ) ≤ 3 := by exact_mod_cast planes_card _
  have m := ENNReal.toReal_nonneg (a:=rampMass)
  calc
    _ ≤ (3:ℝ) * (3 * (rampMass.toReal * (w.L:ℝ)^2)) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by ring

include a in
theorem lost_le (hb : 0 < b) (s : Scales w) (r1 : 1 ≤ w.r₀) :
    premium (p.lost δ Fl) ≤ (p.marks δ).card * (edgeCost b * (w.L:ℝ)^2) := by
  have z := bin_sum (p.slot δ) (p.lost δ Fl) (p.marks δ)
    (fun e h => a.mark e (p.mem_lost.mp h).1) (fun e => e.r^(3/2:ℝ))
  change _ = premium (p.lost δ Fl) at z
  rw [← z,← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => a.lost_slot hb s r1 j

#print axioms lost_le
end Situated
end FH.P84R
