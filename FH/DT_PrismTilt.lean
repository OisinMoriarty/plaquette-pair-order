/-
Heterogeneous tilts on adaptive leaves. A coefficient outside the unit ball can occur only at a repeated wrap, in which case the quadratic budget pays for dividing the entire domain into unit cells.
-/
import FH.DT_PrismEnergy
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable [NeZero m] {q : Prism i} {c : Colors i}

variable {α : boxRoots m L i c → ℝ} {z z' : boxRoots m L i c} {g : Grid m L}

variable {P : Params} {h : THist}

def Tame (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ) : Prop :=
  ∀ g, |coeff q c α g| ≤ 1

def repeatK : ℝ := 8^3 * 216^2

theorem repeat_cost (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (hα : ∀ z, |α z| ≤ 1) (h : ¬ Tame q c α) :
    (m:ℝ)^3 ≤ repeatK * quad i α := by
  unfold Tame at h
  push_neg at h
  obtain ⟨u,v⟩ := h
  have e : ∃ z : boxRoots m L i c, mult q z.1 u ≠ 0 := by
    by_contra! g
    rw [coeff_zero α g,abs_zero] at v
    norm_num at v
  obtain ⟨z,x⟩ := e
  rw [coeff_one α x,abs_mul,Nat.abs_cast] at v
  have w : (1:ℝ) < mult q z.1 u :=
    v.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (hα z))
  have rare : L < 4 * 2^i := by
    by_contra! d
    exact w.not_ge (by exact_mod_cast mult_one (d.trans b.length) d q z.1 u)
  have ml : (m:ℝ) ≤ 8*(2:ℝ)^i := by
    have r : (L:ℝ) < 4 * 2^i := by exact_mod_cast rare
    linarith [b.period,mul_le_mul_of_nonneg_left b.two (Nat.cast_nonneg L)]
  have u1 : 1 ≤ |α z| * 216 :=
    v.le.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast mult_bound a.size b.size q z.1 u) (abs_nonneg _))
  have u2 := pow_le_pow_left₀ zero_le_one u1 2
  rw [one_pow,mul_pow,sq_abs] at u2
  have u3 : 1 ≤ (∑ z, α z^2) * 216^2 := u2.trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f:=fun y => α y ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ z)) (by positivity))
  refine le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) ml 3)
    ((le_mul_of_one_le_right (by positivity) u3).trans_eq ?_)
  unfold repeatK quad
  ring

def field (q : Prism i) (f v : ℝ) : V3_D :=
  if q.1.1.1 then
    if q.1.2.1 then ![v,0,0] else ![0,v,0]
  else ![0,0,v/f]

theorem field_sq_le (q : Prism i) {f : ℝ} (hf : 1 ≤ f) (v : ℝ) :
    n3 (field q f v) ^ 2 ≤ v ^ 2 := by
  rw [FH.KQ.n3_sq,V3_D.sq,Fin.sum_univ_three]
  unfold field
  split_ifs <;> simp
  rw [div_pow]
  exact div_le_self (sq_nonneg _) (one_le_pow₀ hf)

def tilt (q : Prism i) (c : Colors i) (t : ℝ) (α : boxRoots m L i c → ℝ) (p : Pad) : V3_D :=
  if p.j = 0 then 0 else field q (dt m L) (coeff q c α (sample m L t p))

def tree (m L j : ℕ) [NeZero m] [NeZero L] (t : ℝ) (q : Prism i) (c : Colors i) :=
  leaves m j (stable m L t q c)

theorem tilt_le (b : Frame m L i t (dt m L)) (u : j = 0 ∨ Tame q c α)
    (hp : p ∈ tree m L j t q c) : n3 (tilt q c t α p) ≤ 1 := by
  rw [tilt]
  split
  · simp [n3]
  next e =>
    have h := u.resolve_left (by
      rintro rfl
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 hp
      exact e (Nat.eq_zero_of_le_zero level_le))
    have g := field_sq_le q b.one (coeff q c α (sample m L t p))
    have h' := abs_le.1 (h (sample m L t p))
    nlinarith

theorem tilt_energy (a : Frame m m i 0 1) (b : Frame m L i t (dt m L))
    (j : ℕ) (q : Prism i) (c : Colors i) (α : boxRoots m L i c → ℝ) :
    energy Pad.box (tree m L j t q c) (tilt q c t α) ≤ geoK * quad i α := by
  refine le_trans ?_ (field_sq a b q α)
  have eq : energy Pad.box (tree m L j t q c) (tilt q c t α) =
      ∑ v ∈ space m, n3 (tilt q c t α (pick m j (stable m L t q c) v)) ^ 2 := by
    unfold energy tree
    rw [← transfer m j (stable m L t q c) (fun p => n3 (tilt q c t α p) ^ 2)]
    exact Finset.sum_congr rfl fun p _ => by rw [Pad.vol,mul_comm]
  rw [eq]
  refine Finset.sum_le_sum fun v hv => ?_
  let p := pick m j (stable m L t q c) v
  have hp : p ∈ tree m L j t q c := pick_leaf hv
  have x : v ∈ region p := self_region _ _
  obtain ⟨g,r⟩ := leaf_allow hp
  change n3 (tilt q c t α p)^2 ≤ _
  rw [tilt]
  split
  · simp [n3,sq_nonneg]
  next e =>
    rw [tag_flat a b g (r.resolve_left e).2 α x]
    exact field_sq_le q b.one _

end Oct
end FH.DT
#print axioms FH.DT.Oct.repeat_cost
#print axioms FH.DT.Oct.tilt_energy

