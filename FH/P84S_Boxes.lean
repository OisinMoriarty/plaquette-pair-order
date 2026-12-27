/-
The lifted cube action. An integer site x maps to c-x, so the spatial
face through the gap just before x maps to the gap before c+1-x.
The phase origin is carried modulo 256 and rounding directions flip.
-/
import FH.P84S_Point
import FH.SY_LawAll
open FH.PA FH.PB
noncomputable section
namespace FH.P84S

namespace Sign

def start : Sign → ℤ → ℕ → ℤ
  | .keep,x,_ => x
  | .turn c,x,L => c + 1 - x - L

def lower : Sign → ℝ → ℝ → ℝ
  | .keep,t,_ => t
  | .turn c,t,l => c - t - l

def axisPhase : Sign → ℤ → ℤ
  | .keep,o => o
  | .turn c,o => FH.SY.offT c (FH.SY.offR o)

def flip (σ : Sign) (b : Bool) := if σ.rev then !b else b

variable (σ : Sign)

@[simp] lemma start_start (x : ℤ) (L : ℕ) : σ.start (σ.start x L) L = x := by
  cases σ <;> simp only [start] <;> ring
@[simp] lemma lower_lower (t l : ℝ) : σ.lower (σ.lower t l) l = t := by
  cases σ <;> simp only [lower] <;> ring
@[simp] lemma axisPhase_twice (o : ℤ) : σ.axisPhase (σ.axisPhase o) = o := by
  cases σ <;> simp only [axisPhase,FH.SY.offR,FH.SY.offT] <;> omega
@[simp] lemma flip_flip (b : Bool) : σ.flip (σ.flip b) = b := by
  cases h : σ.rev <;> simp [flip,h]

theorem phase_offset (o : ℤ) : (256:ℤ) ∣ σ.idx (-1) o - σ.axisPhase o := by
  cases σ <;> simp only [idx,axisPhase,FH.SY.offR,FH.SY.offT] <;> omega

theorem start_centre (x : ℤ) (L : ℕ) :
    ((σ.start x L:ℤ):ℝ) + ((L:ℝ)-1)/2 = σ.real ((x:ℝ) + ((L:ℝ)-1)/2) := by
  cases σ <;> simp [start,real] <;> ring

theorem lower_centre (t l : ℝ) : σ.lower t l + l/2 = σ.real (t+l/2) := by
  cases σ <;> simp [lower,real] <;> ring

theorem start_mem (x : ℤ) (L : ℕ) (u : ℤ) :
    σ.idx 0 u ∈ Finset.Ico (σ.start x L) (σ.start x L + L) ↔
      u ∈ Finset.Ico x (x+L) := by
  cases σ <;> simp only [Finset.mem_Ico,start,idx] <;> omega

theorem lower_mem (t l u : ℝ) :
    σ.real u ∈ Set.Ioo (σ.lower t l) (σ.lower t l+l) ↔ u ∈ Set.Ioo t (t+l) := by
  cases σ with
  | keep => rfl
  | turn c =>
    simp only [Set.mem_Ioo,lower,real]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
end Sign

def mid (Q : Box) : Triple :=
  (Q.x1 + ((Q.L1:ℝ)-1)/2,Q.x2 + ((Q.L2:ℝ)-1)/2,Q.t0 + Q.len/2)

namespace Motion
variable (m : Motion) (Q : Box)

def phase (p : Phase) : Phase :=
  ⟨(m.x.axisPhase p.o.1,m.y.axisPhase p.o.2),m.x.flip p.up1,m.y.flip p.up2,m.t.flip p.rev⟩

def box : Box := {Q with
    x1 := m.x.start Q.x1 Q.L1
    x2 := m.y.start Q.x2 Q.L2
    t0 := m.t.lower Q.t0 Q.len
    ph := m.phase Q.ph}

@[simp] lemma phase_phase (p : Phase) : m.phase (m.phase p) = p := by simp [phase]
@[simp] theorem box_box : m.box (m.box Q) = Q := by simp [box]
@[simp] theorem mid_box : mid (m.box Q) = m.vec (mid Q) := by
  simp only [box,mid,vec,Sign.start_centre,Sign.lower_centre]
theorem sites (x : Site) : m.site x ∈ (m.box Q).sites ↔ x ∈ Q.sites := by
  simp only [Box.sites,Finset.mem_product,box,site,Sign.start_mem]
theorem times (s : ℝ) : m.t.real s ∈ Set.Ioo (m.box Q).t0 (m.box Q).t1 ↔
    s ∈ Set.Ioo Q.t0 Q.t1 := m.t.lower_mem _ _ _

theorem endpoints_same (h : m.t.rev = false) :
    (m.box Q).t0 = m.t.real Q.t0 ∧ (m.box Q).t1 = m.t.real Q.t1 := by
  cases r : m.t <;> simp [box,Box.t1,r,Sign.lower,Sign.real] at * <;> contradiction

theorem endpoints_swap (h : m.t.rev = true) :
    (m.box Q).t0 = m.t.real Q.t1 ∧ (m.box Q).t1 = m.t.real Q.t0 := by
  cases r : m.t with
  | keep => rw [r] at h; contradiction
  | turn k =>
    simp only [box,Box.t1,r,Sign.lower,Sign.real]
    constructor <;> ring

end Motion
end FH.P84S
#print axioms FH.P84S.Sign.phase_offset
#print axioms FH.P84S.Motion.box_box
#print axioms FH.P84S.Motion.mid_box
#print axioms FH.P84S.Motion.sites
#print axioms FH.P84S.Motion.endpoints_swap
