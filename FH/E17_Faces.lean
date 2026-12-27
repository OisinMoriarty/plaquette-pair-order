/-
FH.E17_Faces. The two closed integer strips have joint cost at most 1/25 for shifts of width at least 2048, independently of the side.
-/
import FH.BP_Faces
import FH.FR_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.E17
open FH FH.U FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {u : ℝ}
theorem card_half (h : 8192 ≤ u) (c : ℝ) : ((nearInts u c).card:ℝ) ≤ u/2 := by
  let a := c-u/8-1
  let b := c+u/8+1
  have ab : a ≤ b := by unfold a b;linarith
  have p : ⌊a⌋ ≤ ⌈b⌉ := by
    exact_mod_cast ((Int.floor_le _).trans (ab.trans (Int.le_ceil _)))
  change ((Finset.Icc ⌊a⌋ ⌈b⌉).card:ℝ) ≤ u/2
  rw [Int.card_Icc,show ((⌈b⌉+1-⌊a⌋).toNat:ℝ) = ((⌈b⌉+1-⌊a⌋:ℤ):ℝ) from by
    exact_mod_cast Int.toNat_of_nonneg (show (0:ℤ) ≤ ⌈b⌉+1-⌊a⌋ by omega)]
  push_cast
  have e : b-a=u/4+2 := by unfold a b;ring
  linarith only [e,h,Int.ceil_lt_add_one b,Int.lt_floor_add_one a]

theorem single (h : 8192 ≤ u) (c : ℝ) :
    Cover u (1/50) (fun v => ∀ j : ℤ, η < |v.2.2+c-j|) := by
  have hu : 0 < u := by linarith
  have he : 0 ≤ η := by norm_num [η]
  have k := cover_all (nearInts u c)
    (t:=fun j v => η < |coord .t v - (j-c)|)
    (fun j _ => outside hu he .t (j-c))
  have b := mul_le_mul_of_nonneg_right (card_half h c) (show 0 ≤ 8*η/u by positivity)
  rw [show u/2*(8*η/u) = 4*η by field_simp;ring] at b
  refine (k.raise (b.trans (show 4*η ≤ 1/50 by norm_num [η]))).weaken ?_
  intro v hv a j
  by_contra! no
  obtain ⟨r,s⟩ := abs_le.mp no
  unfold η at r s
  have hx : -(1/8*u) ≤ v.2.2 ∧ v.2.2 ≤ 1/8*u := hv.2.2
  have m : j ∈ nearInts u c := by
    apply Finset.mem_Icc.2
    constructor
    · exact_mod_cast (Int.floor_le (c-u/8-1)).trans (show c-u/8-1 ≤ (j:ℝ) by linarith)
    · exact_mod_cast (show (j:ℝ) ≤ c+u/8+1 by linarith).trans (Int.le_ceil _)
  exact (a j m).not_ge (by simpa only [coord,show v.2.2-(j-c)=v.2.2+c-j by ring] using no)

theorem pair {a : ℝ} (h : 8192 ≤ a) (hu : 0 < u) (ph : Phase) (z : V3) :
    Cover a (1/25) (fun v => B.Excl (cand ph z u v)) := by
  have p := (single h (z.2.2-u/2)).both (single h (z.2.2+u/2))
  rw [show (1:ℝ)/50+1/50=1/25 by norm_num] at p
  refine p.weaken ?_
  intro v _ q j
  simp only [Box.t1,cand,if_pos hu]
  rw [show z.2.2+v.2.2-u/2=v.2.2+(z.2.2-u/2) by ring,
      show v.2.2+(z.2.2-u/2)+u=v.2.2+(z.2.2+u/2) by ring]
  exact ⟨q.1 j,q.2 j⟩


#print axioms pair
end FH.E17
