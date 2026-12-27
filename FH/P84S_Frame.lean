/-
A symmetric interior window. Both the original and transformed centre
must lie in the central quarter of the chart, with no modular correction.
It covers every refined cell of either contributing prefix fibre.
-/
import FH.P84S_Affine
import FH.P84S_AttachedPrefix
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S

def Band (n : ℕ) (u : ℝ) := (n:ℝ)/8 ≤ u ∧ u ≤ 3*(n:ℝ)/8
def Central (n : ℕ) (u : Triple) := Band n u.1 ∧ Band n u.2.1 ∧ Band n u.2.2

variable {n : ℕ} {x y : ℝ} {X : Finset Cell} {ρ₀ ρ : ℝ}

theorem Band.interior [NeZero n] (h : Band n x) : 0 < x ∧ x < n := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  unfold Band at h
  constructor <;> linarith

theorem Band.close (h : Band n x) (k : Band n y) [NeZero n] : cdf n (x-y) = x-y := by
  have h₀ : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  apply FH.CN.cdf_eq h₀
  unfold Band at *
  rw [abs_lt]; constructor <;> linarith

theorem Sign.isometry (σ : Sign) (a b : ℝ) : |σ.real a - σ.real b| = |a-b| := by
  cases σ with
  | keep => rfl
  | turn k => simp only [real]; rw [show (k:ℝ)-a-(k-b) = -(a-b) by ring,abs_neg]

def centre (z : Cell) : Triple :=
  ((z.1.1:ℝ),(z.1.2:ℝ),(z.2:ℝ)+1/2)

def Close (u v : Triple) : Prop :=
  |u.1-v.1| ≤ 1/2 ∧ |u.2.1-v.2.1| ≤ 1/2 ∧ |u.2.2-v.2.2| ≤ 1/2

namespace Motion
variable (m : Motion)
def AR (n : ℕ) (u v : Triple) : Prop := v = m.vec u ∧ Central n u ∧ Central n v

theorem centre_cell (z : Cell) : m.vec (centre z) = centre (m.cell z) := by
  simp only [centre,vec,cell,site,Sign.int_idx,Prod.mk.injEq,true_and]
  cases m.t <;> simp [Sign.real,Sign.idx] <;> ring

theorem close {u v : Triple} (h : Close u v) : Close (m.vec u) (m.vec v) := by
  simpa only [Close,vec,Sign.isometry] using h

variable [NeZero n]

open Classical in
def frame (n : ℕ) [NeZero n] : Finset (RC n n) :=
  Finset.univ.filter fun c => m.AR n (pos c) (pos (m.rc c))

theorem mem_frame {c : RC n n} :
    c ∈ m.frame n ↔ m.AR n (pos c) (pos (m.rc c)) := by
  simp only [frame,Finset.mem_filter,Finset.mem_univ,true_and]

theorem frame_image : (m.frame n).image m.rc = m.frame n := by
  have h : ∀ c ∈ m.frame n, m.rc c ∈ m.frame n := by
    intro c hc
    obtain ⟨e,f,g⟩ := m.mem_frame.mp hc
    rw [m.mem_frame,m.rc_rc]
    exact ⟨by rw [e,m.vec_vec],g,f⟩
  ext c
  constructor
  · intro hc
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hc
    exact h x hx
  · intro hc
    exact Finset.mem_image.mpr ⟨_,h _ hc,m.rc_rc _⟩

omit [NeZero n] in
theorem pos_range (c : RC n n) :
    (0 ≤ (pos c).1 ∧ (pos c).1 ≤ n) ∧ (0 ≤ (pos c).2.1 ∧ (pos c).2.1 ≤ n) ∧
    (0 ≤ (pos c).2.2 ∧ (pos c).2.2 ≤ n) := by
  have bound (i : Fin n) : (0:ℝ) ≤ (i:ℕ) ∧ ((i:ℕ):ℝ) + 1 ≤ n :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast i.isLt⟩
  have a := bound c.1.1.1
  have b := bound c.1.1.2
  have t := bound c.1.2
  simp only [pos]
  split_ifs <;> constructor <;> repeat' first | constructor | linarith

theorem frame_of (c : RC n n) (a : Central n (pos c)) (b : Central n (m.vec (pos c))) :
    c ∈ m.frame n := by
  obtain ⟨h₁,h₂,h₃⟩ := m.pos_maps c
  obtain ⟨k₁,k₂,k₃⟩ := pos_range (m.rc c)
  have e : pos (m.rc c) = m.vec (pos c) :=
    Prod.ext (h₁.exact b.1.interior k₁) (Prod.ext
      (h₂.exact b.2.1.interior k₂) (h₃.exact b.2.2.interior k₃))
  exact m.mem_frame.mpr ⟨e,a,e.symm ▸ b⟩

end Motion

theorem Scale.margin (s : Scale n X ρ₀ ρ) {z : Cell} (hz : z ∈ window n n X) :
    let good (i : ℤ) := (n:ℤ) + 16 ≤ 8*i ∧ 8*i + 16 ≤ 3*n
    good z.1.1 ∧ good z.1.2 ∧ good z.2 := by
  have h : 20 * FH.cdiam X ≤ n := by
    exact_mod_cast (show (20 * FH.cdiam X:ℝ) ≤ n by
      linarith [s.high,s.diam,s.low,s.range])
  have hn : 560000 ≤ n := by
    exact_mod_cast (show (560000:ℝ) ≤ n by linarith [s.low,s.range,s.high])
  obtain ⟨z,hz₀,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨⟨a,ha,e₁⟩,l₁⟩ := FH.CN.lo_at s.ne fun z => z.1.1
  obtain ⟨⟨b,hb,e₂⟩,l₂⟩ := FH.CN.lo_at s.ne fun z => z.1.2
  obtain ⟨⟨c,hc,e₃⟩,l₃⟩ := FH.CN.lo_at s.ne fun z => z.2
  have a₁ := abs_le.mp (FH.CN.crd hz₀ ha).1
  have b₁ := abs_le.mp (FH.CN.crd hz₀ hb).2.1
  have c₁ := abs_le.mp (FH.CN.crd hz₀ hc).2.2
  have l₁ := l₁ z hz₀; have l₂ := l₂ z hz₀; have l₃ := l₃ z hz₀
  dsimp only [sA,sT] at *
  omega

theorem Scale.central (s : Scale n X ρ₀ ρ) {z : Cell} (hz : z ∈ window n n X)
    {p : Triple} (h : Close p (centre z)) : Central n p := by
  have one (i : ℤ) (a : (n:ℤ) + 16 ≤ 8*i ∧ 8*i + 16 ≤ 3*n)
      (x : ℝ) (k : |x-i| ≤ 1) : Band n x := by
    have a₁ : (n:ℝ) + 16 ≤ 8*i := by exact_mod_cast a.1
    have a₂ : 8*(i:ℝ) + 16 ≤ 3*n := by exact_mod_cast a.2
    rw [abs_le] at k
    constructor <;> linarith
  obtain ⟨a,b,c⟩ := s.margin hz
  simp only [Close,centre,abs_le] at h
  exact ⟨one _ a _ (by rw [abs_le]; constructor <;> linarith),
    one _ b _ (by rw [abs_le]; constructor <;> linarith),
    one _ c _ (by rw [abs_le]; constructor <;> linarith)⟩

variable [NeZero n]

lemma tj_value {i : ℤ} (h : 0 ≤ i ∧ i < n) : ((tj n i : ℕ) : ℤ) = i := by
  show ((i % (n:ℤ)).toNat:ℤ) = i
  rw [Int.emod_eq_of_lt h.1 h.2,Int.toNat_of_nonneg h.1]

theorem Scale.near (s : Scale n X ρ₀ ρ) {z : Cell} (hz : z ∈ window n n X)
    {c : RC n n} (e : (tp n z.1,tj n z.2) = c.1) : Close (pos c) (centre z) := by
  obtain ⟨⟨a,b,f,g⟩,i,j⟩ := s.fits.2 _ hz
  have tv (u : ℤ) (h : 0 ≤ u ∧ u < n) : ((tj n u : ℕ):ℝ) = u := by
    exact_mod_cast (tj_value h)
  have ex : (((tp n z.1).1:ℕ):ℝ) = z.1.1 := tv _ ⟨a,b⟩
  have ey : (((tp n z.1).2:ℕ):ℝ) = z.1.2 := tv _ ⟨f,g⟩
  simp only [Close,pos,centre,← e,ex,ey,tv _ ⟨i,j⟩,abs_le]
  split_ifs <;> constructor <;> repeat' first | constructor | linarith

theorem Scale.covers (s : Scale n X ρ₀ ρ) (r : Dir)
    {S : Finset (RC n n)} (e : hul S = img n n X) :
    S ⊆ (r.centred n n X).frame n := by
  intro c hc
  have h := FH.SY.hul_self hc
  rw [e] at h
  obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h
  have h₁ := s.near hz hz'
  have h₂ := (r.centred n n X).close h₁
  rw [Motion.centre_cell] at h₂
  apply Motion.frame_of _ _ (s.central hz h₁)
  exact (s.image r).central (by rw [r.window_image]; exact Finset.mem_image_of_mem _ hz) h₂

end FH.P84S
#print axioms FH.P84S.Motion.frame_image
#print axioms FH.P84S.Scale.margin
#print axioms FH.P84S.Scale.covers
