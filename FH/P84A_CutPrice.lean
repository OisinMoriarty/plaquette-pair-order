/-
Uniform loss at one time cut, without a term proportional to the slab height.
-/
import FH.P84A_Seam
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

def discrepancy (Φ : MPot) (d : ℕ) (a b c : ℤ) (w y : Word)
    (l l' : List Timed) (X : Finset Cell) : ℝ :=
  contribution Φ d a c ⟨w,l++l'⟩ X -
    (contribution Φ d a b ⟨w,l⟩ X + contribution Φ d b c ⟨y,l'⟩ X)

theorem dropped (hΦ : FHG.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (ab : a ≤ b) (bc : b ≤ c)
    (f : discrepancy Φ d a b c w y l l' X ≠ 0) :
    ¬ contained d a b X ∧ ¬ contained d b c X := by
  unfold discrepancy contribution at f
  constructor
  · intro h
    have h' : contained d a c X :=
      ⟨h.1,h.2.1,fun x hx => ⟨(h.2.2 x hx).1, (h.2.2 x hx).2.trans_le bc⟩⟩
    obtain ⟨x,hx⟩ := h.1
    have no : ¬ contained d b c X := fun r => (h.2.2 x hx).2.not_ge (r.2.2 x hx).1
    rw [if_pos h',if_pos h,if_neg no,add_zero,
      term_left hΦ p (fun t ht => (h.2.2 t ht).2),sub_self] at f
    exact f rfl
  · intro h
    have h' : contained d a c X :=
      ⟨h.1,h.2.1,fun x hx => ⟨ab.trans (h.2.2 x hx).1,(h.2.2 x hx).2⟩⟩
    obtain ⟨x,hx⟩ := h.1
    have no : ¬ contained d a b X := fun r => (r.2.2 x hx).2.not_ge (h.2.2 x hx).1
    rw [if_pos h',if_neg no,if_pos h,zero_add,
      term_right hΦ p (fun t ht => (h.2.2 t ht).1),sub_self] at f
    exact f rfl

theorem discarded_hits (hΦ : FHGR.U.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (ab : a ≤ b) (bc : b ≤ c)
    (f : discrepancy Φ d a b c w y l l' X ≠ 0) :
    (∃ x ∈ plane d b, x ∈ X) ∧
      discrepancy Φ d a b c w y l l' X = contribution Φ d a c ⟨w,l++l'⟩ X := by
  obtain ⟨hl,hr⟩ := dropped hΦ.toPotOkM p ab bc f
  have e : discrepancy Φ d a b c w y l l' X = contribution Φ d a c ⟨w,l++l'⟩ X := by
    unfold discrepancy contribution
    rw [if_neg hl,if_neg hr,zero_add,sub_zero]
  refine ⟨?_,e⟩
  rw [e] at f
  obtain ⟨h,m,n⟩ := contribution_info f
  have conn : FH.B.Conn X := by by_contra k; exact n (hΦ.conn X k _ _)
  obtain ⟨u,hu,tu⟩ : ∃ u ∈ X, u.2 < b := by
    by_contra! k
    exact hr ⟨h.1,h.2.1,fun t ht => ⟨k t ht,(h.2.2 t ht).2⟩⟩
  obtain ⟨v,hv,tv⟩ : ∃ v ∈ X, b ≤ v.2 := by
    by_contra! k
    exact hl ⟨h.1,h.2.1,fun t ht => ⟨(h.2.2 t ht).1,k t ht⟩⟩
  exact meet_plane m h.2.1 conn hu hv tu tv

theorem cut_energy (hΦ : FHGR.U.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (ab : a ≤ b) (bc : b ≤ c) (d : ℕ) :
    |energy Φ d a c ⟨w,l++l'⟩ - (energy Φ d a b ⟨w,l⟩ + energy Φ d b c ⟨y,l'⟩)| ≤
      9 * (d:ℝ)^2 := by
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  have k := r.charge (f:=discrepancy Φ d a b c w y l l') (plane d b) zero_le_one (by
    intro X hx
    obtain ⟨⟨u,hu,hm⟩,e⟩ := discarded_hits hΦ p ab bc hx
    refine ⟨u,hu,hm,?_⟩
    rw [e,one_mul]
    exact (r.cost _).trans (r.scale _))
  have sm := energy_bound hΦ.toPotOkM d
  unfold energy
  rw [← (sm a b ⟨w,l⟩).1.tsum_add (sm b c ⟨y,l'⟩).1,
    ← (sm a c ⟨w,l++l'⟩).1.tsum_sub ((sm a b ⟨w,l⟩).1.add (sm b c ⟨y,l'⟩).1)]
  exact k.2.trans_eq (by rw [one_mul,plane_card]; push_cast; rfl)

theorem cut_occ (p : Temporal.Path (b:ℝ) l l' w y z) (ab : a < b) (bc : b < c)
    (d : ℕ) : occ d a c w (l++l') = occ d a b w l + occ d b c y l' := by
  let Q := Temporal.slab (tbox d 1) a c (Int.cast_lt.mpr (ab.trans bc))
  have hQ : Q.t1 = c := slab_end ..
  have h : Interior Q b := ⟨Int.cast_lt.mpr ab,(Int.cast_lt.mpr bc).trans_eq hQ.symm⟩
  have s := p.occupation_sum h
  unfold occupation at s
  rw [first_end,last_end,hQ] at s
  exact s

theorem cut_price (hΦ : FHGR.U.PotOkM ε Φ) (p : Temporal.Path (b:ℝ) l l' w y z)
    (ab : a < b) (bc : b < c) (P : Params) (d : ℕ) :
    |price P Φ d a c w (l++l') - (price P Φ d a b w l + price P Φ d b c y l')| ≤
      9 * (d:ℝ)^2 := by
  unfold price
  rw [cut_occ p ab bc]
  refine le_trans (le_of_eq ?_) (cut_energy hΦ p ab.le bc.le d)
  congr 1
  ring

#print axioms discarded_hits
#print axioms cut_energy
#print axioms cut_occ
#print axioms cut_price
end FH.P84A
