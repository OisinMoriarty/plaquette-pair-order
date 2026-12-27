/-
Face choice for a crossing. Reflections never interchange the priority
of the two axes. The opposite sides of one axis cannot both be selected
at a site of a sampled cube.
-/
import FH.P84S_Admission
import FH.P84S_Compare
open FH.PA FH.PB FH.R6 Classical
noncomputable section
namespace FH.P84S

variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}

def outsideAt (Q : Box) (a : Ac n) (z : Site) : Prop :=
  z ∉ Q.sites ∧ ∃ v ∈ uo a, v.1 = tp n z ∧ ¬ inS Q v.1

def step (z : Site) : Face → Site
  | .x1lo => (z.1 - 1,z.2)
  | .x1hi => (z.1 + 1,z.2)
  | .x2lo => (z.1,z.2 - 1)
  | .x2hi => (z.1,z.2 + 1)
  | _ => z

def gate (p : Face → Prop) (f g : Face) (w : Option Face) : Option Face :=
  if p f then some f else if p g then some g else w

def sideOf (Q : Box) (a : Ac n) (z : Site) : Option Face :=
  let p := fun f => outsideAt Q a (step z f)
  gate p .x1lo .x1hi (gate p .x2lo .x2hi none)

namespace Motion
theorem step_site (m : Motion) (z : Site) (f : Face) :
    step (m.site z) (m.face f) = m.site (step z f) := by
  cases f <;> first
    | solve | cases e : m.x <;> simp [step,site,face,e,Sign.rev,Sign.idx] <;> omega
    | solve | cases e : m.y <;> simp [step,site,face,e,Sign.rev,Sign.idx] <;> omega
    | solve | cases e : m.t <;> simp [step,site,face,e,Sign.rev,Sign.idx]

lemma gate_image (m : Motion) {p q : Face → Prop} (f g : Face) (w : Option Face)
    (e : ∀ u, q (m.face u) ↔ p u)
    (hf : (m.face f = f ∧ m.face g = g) ∨ (m.face f = g ∧ m.face g = f))
    (hn : ¬(p f ∧ p g)) :
    gate q f g (w.map m.face) = (gate p f g w).map m.face := by
  have ef := e f
  have eg := e g
  rcases hf with ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at ef <;> rw [b] at eg
  all_goals
    by_cases x : p f
    · have y : ¬p g := fun h => hn ⟨x,h⟩
      simp [gate,ef,eg,x,y,a]
    · simp only [gate,ef,eg,if_neg x]
      by_cases y : p g <;> simp [y,b]

namespace CR
variable (c : m.CR n Q Q')
include c

theorem lengths : 2 ≤ Q.L1 ∧ 2 ≤ Q.L2 := by
  have h := c.legal.1.2
  have hx : (2:ℝ) ≤ Q.L1 := by
    have := abs_le.mp h.2.1
    norm_num [b₀] at this
    linarith [c.side]
  rw [← h.1]
  exact ⟨by exact_mod_cast hx,by exact_mod_cast hx⟩

theorem sizes : Q.L1 ≤ n ∧ Q.L2 ≤ n := by
  have a := c.interior.x
  have b := c.interior.y
  omega

theorem site_mem (z : Site) : m.site z ∈ Q'.sites ↔ z ∈ Q.sites := by
  rw [c.box,m.sites]

theorem outsideAt_iff (a : Ac n) (z : Site) :
    outsideAt Q' (m.ac a) (m.site z) ↔ outsideAt Q a z := by
  unfold outsideAt
  rw [c.site_mem,← m.pl_tp]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨u,hu,he,ho⟩
    exact ⟨m.unit u,by simpa only [ac_ac] using m.mem_uo.mpr hu,
      (congrArg m.pl he).trans (m.pl_pl _),
      fun h => ho (by simpa only [pl_pl] using (c.base (m.pl u.1)).mpr h)⟩
  · rintro ⟨u,hu,he,ho⟩
    exact ⟨m.unit u,m.mem_uo.mpr hu,congrArg m.pl he,fun h => ho ((c.base _).mp h)⟩

theorem side_of (a : Ac n) {z : Site} (hz : z ∈ Q.sites) :
    sideOf Q' (m.ac a) (m.site z) = (sideOf Q a z).map m.face := by
  let p := fun f => outsideAt Q a (step z f)
  let q := fun f => outsideAt Q' (m.ac a) (step (m.site z) f)
  have e (f : Face) : q (m.face f) ↔ p f := by
    simp only [p,q,step_site,c.outsideAt_iff]
  have h := c.lengths
  have hx : ¬(p .x1lo ∧ p .x1hi) := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩
    simp only [step,Box.sites,Finset.mem_product,Finset.mem_Ico] at hz a b
    omega
  have hy : ¬(p .x2lo ∧ p .x2hi) := by
    rintro ⟨⟨a,_⟩,⟨b,_⟩⟩
    simp only [step,Box.sites,Finset.mem_product,Finset.mem_Ico] at hz a b
    omega
  have y := m.gate_image .x2lo .x2hi none e (by cases v : m.y.rev <;> simp [face,v]) hy
  change gate q .x1lo .x1hi (gate q .x2lo .x2hi (Option.map m.face none)) = _
  rw [y]
  exact m.gate_image _ _ _ e (by cases v : m.x.rev <;> simp [face,v]) hx
end CR
end Motion
end FH.P84S
#print axioms FH.P84S.Motion.CR.lengths
#print axioms FH.P84S.Motion.CR.outsideAt_iff
#print axioms FH.P84S.Motion.CR.side_of
