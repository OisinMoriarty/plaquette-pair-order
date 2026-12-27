/-
Output sequences along a site determine both the right and left limits.
Canonical storage may resort distinct actions at the same clock.
-/
import FH.Weak_Loc
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Weak
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

variable {ω ω' : HB d J} {x : Pl d}

def Tags (ω ω' : Hs d) (x : Pl d) : Prop :=
  ∀ i, At ω x i → ∃ j, At ω' x j ∧ ω'.2 j = ω.2 i ∧ outL ω' x j = outL ω x i

theorem most {p : ℝ → Prop} (h : Tags ω.1 ω'.1 x) (k : Tags ω'.1 ω.1 x)
    {i : Fin ω.1.1.1} (hi : p (ω.1.2 i)) (a : At ω.1 x i)
    (l : ∀ j, p (ω.1.2 j) → At ω.1 x j → j ≤ i) :
    ∃ i', p (ω'.1.2 i') ∧ At ω'.1 x i' ∧
      (∀ j, p (ω'.1.2 j) → At ω'.1 x j → j ≤ i') ∧ outL ω'.1 x i' = outL ω.1 x i := by
  obtain ⟨i',a',e,f⟩ := h i a
  refine ⟨i',e.symm ▸ hi,a',?_,f⟩
  intro j h' b
  obtain ⟨u,c,r,-⟩ := k j b
  have he := can_le ω.2 (l u (r.symm ▸ h') c)
  rw [r,← e] at he
  rcases he.eq_or_lt with eq|lt
  · exact (at_uniq ω'.2 eq b a').le
  · exact (can_mono ω'.2 lt).le

theorem tags_vl (h : Tags ω.1 ω'.1 x) (k : Tags ω'.1 ω.1 x)
    (e : ω.1.1.2.1 x = ω'.1.1.2.1 x) (t : ℝ) :
    vl ω.1 x t = vl ω'.1 x t := by
  by_cases a : ∃ i, ω.1.2 i ≤ t ∧ At ω.1 x i
  · obtain ⟨i,p,r,u⟩ := last_ex (fun s => s ≤ t) a
    obtain ⟨j,q,b,v,f⟩ := most (p:=fun s => s ≤ t) h k p r u
    rw [vl_last p r u, vl_last q b v, f]
  · push_neg at a
    rw [vl_none a,vl_none _]
    · exact e
    · intro j p b
      obtain ⟨i,r,f,-⟩ := k j b
      exact a i (f.trans_le p) r

theorem tags_vm (h : Tags ω.1 ω'.1 x) (k : Tags ω'.1 ω.1 x)
    (e : ω.1.1.2.1 x = ω'.1.1.2.1 x) (t : ℝ) :
    vm ω.1 x t = vm ω'.1 x t := by
  by_cases a : ∃ i, ω.1.2 i < t ∧ At ω.1 x i
  · obtain ⟨i,p,r,u⟩ := last_ex (fun s => s < t) a
    obtain ⟨j,q,b,v,f⟩ := most (p:=fun s => s < t) h k p r u
    rw [vm_last p r u, vm_last q b v, f]
  · push_neg at a
    rw [vm_none a,vm_none _]
    · exact e
    · intro j p b
      obtain ⟨i,r,f,-⟩ := k j b
      exact a i (f.trans_lt p) r

end FH.RiskH.Weak
#print axioms FH.RiskH.Weak.tags_vl
#print axioms FH.RiskH.Weak.tags_vm
