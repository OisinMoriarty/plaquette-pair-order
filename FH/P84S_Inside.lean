/-
Every sampled cube at the relevant scales lies inside the torus with
room for the spatial neighbours. The two temporal cuts have literal,
not merely circular, coordinates.
-/
import FH.P84S_Cells
import FH.R6_Net
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S

structure Interior (n : ℕ) (Q : Box) : Prop where
  x : 1 ≤ Q.x1 ∧ Q.x1 + (Q.L1:ℤ) + 1 ≤ n
  y : 1 ≤ Q.x2 ∧ Q.x2 + (Q.L2:ℤ) + 1 ≤ n
  t : 0 < Q.t0 ∧ Q.t1 < n

variable {n : ℕ} {Q : Box} {a : Triple} {R t : ℝ}

theorem trial_interior (h : Tb a R Q) (p : Central n a)
    (h3 : 3000 ≤ R) (hn : 200 * R ≤ n) : Interior n Q := by
  obtain ⟨px,py,pt⟩ := p
  unfold Band at px py pt
  have l := abs_le.mp h.L.2
  have ly : (Q.L2:ℝ) = Q.L1 := by rw [h.L.1]
  have t := abs_le.mp h.t
  have x := abs_le.mp h.x1
  have y := abs_le.mp h.x2
  have s := h.s1
  have ln := h.len
  constructor
  · exact_mod_cast (show (1:ℝ) ≤ Q.x1 ∧ (Q.x1:ℝ) + Q.L1 + 1 ≤ n by constructor <;> linarith)
  · exact_mod_cast (show (1:ℝ) ≤ Q.x2 ∧ (Q.x2:ℝ) + Q.L2 + 1 ≤ n by constructor <;> linarith)
  · unfold Box.t1
    constructor <;> linarith

namespace Interior
variable (h : Interior n Q)
include h

theorem bounds : Q.t0 < Q.t1 ∧ Q.len < n := by
  have e := h.t
  unfold Box.t1 at *
  constructor <;> linarith [Q.hlen]

theorem local_time (ht : t ∈ Set.Icc Q.t0 Q.t1) : 0 < t ∧ t < n :=
  ⟨h.t.1.trans_le ht.1,ht.2.trans_lt h.t.2⟩

theorem clock (h0 : 0 ≤ t) (hn : t ≤ n) :
    inT Q n t ↔ t ∈ Set.Ioo Q.t0 Q.t1 := by
  haveI : NeZero n := ⟨(Nat.cast_pos.mp (Q.hlen.trans h.bounds.2)).ne'⟩
  rw [inT_ex]
  constructor
  · rintro ⟨k,a,b⟩
    have e : Maps n .keep (t + n*k) t := ⟨k,by simp [Sign.real]⟩
    rw [e.exact (h.local_time ⟨a.le,b.le⟩) ⟨h0,hn⟩]
    exact ⟨a,b⟩
  · exact fun ht => ⟨0,by simpa using ht.1,by simpa using ht.2⟩

theorem no_seam : ¬ inT Q n 0 := by
  rw [h.clock le_rfl (Nat.cast_nonneg _)]
  exact fun e => (h.t.1.not_ge e.1.le)

theorem raw_time (ht : t ∈ Set.Icc Q.t0 Q.t1) :
    Q.t0 + Q.len/2 + cdf n (t - (Q.t0 + Q.len/2)) = t := by
  have n0 : 0 < (n:ℝ) := Q.hlen.trans h.bounds.2
  rw [FH.CN.cdf_eq n0]
  · ring
  rw [abs_lt]
  obtain ⟨a,b⟩ := ht
  unfold Box.t1 at b
  constructor <;> linarith [h.bounds.2]

theorem site {x : Site} (hx : x ∈ Q.sites) :
    1 ≤ x.1 ∧ x.1 + 1 < n ∧ 1 ≤ x.2 ∧ x.2 + 1 < n := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
  have u := h.x
  have v := h.y
  omega

variable [NeZero n]

theorem lift_site {x : Site} (hx : x ∈ Q.sites) : lift (tp n x) = x := by
  have c := h.site hx
  exact Prod.ext (tj_value (i:=x.1) (n:=n) (by omega)) (tj_value (i:=x.2) (n:=n) (by omega))

theorem base (x : Pl n) : inS Q x ↔ lift x ∈ Q.sites := by
  rw [inS_iff]
  constructor
  · rintro ⟨z,hz,rfl⟩
    rwa [h.lift_site hz]
  · exact fun hx => ⟨_,hx,tp_lift x⟩

theorem cut0 : md n Q.t0 = Q.t0 := by
  obtain ⟨k,hk⟩ := md_ex (J:=n) Q.t0
  have e : Maps n .keep Q.t0 (md n Q.t0) := ⟨-k,by simp [Sign.real,hk]⟩
  have a := md_pos (J:=n) Q.t0
  exact e.exact ⟨h.t.1,h.bounds.1.trans h.t.2⟩ ⟨a.1,a.2.le⟩

theorem cut1 : mdR n Q.t1 = Q.t1 := by
  obtain ⟨k,hk⟩ := mdR_ex (J:=n) Q.t1
  have e : Maps n .keep Q.t1 (mdR n Q.t1) := ⟨-k,by simp [Sign.real,hk]⟩
  have a := mdR_pos (J:=n) Q.t1
  exact e.exact ⟨h.t.1.trans h.bounds.1,h.t.2⟩ ⟨a.1.le,a.2⟩

theorem closed {x : Pl n} (hx : inS Q x) (ht : t ∈ Set.Icc Q.t0 Q.t1) :
    cellR (x,t) ∈ cls' (J:=n) Q := by
  obtain ⟨a,b⟩ := h.local_time ht
  apply cell_cl a.le b hx
  have e := h.raw_time ht
  obtain ⟨lo,hi⟩ := ht
  unfold Box.t1 at hi
  rw [abs_le]; constructor <;> linarith

end Interior
end FH.P84S
#print axioms FH.P84S.trial_interior
#print axioms FH.P84S.Interior.clock
#print axioms FH.P84S.Interior.raw_time
#print axioms FH.P84S.Interior.base
#print axioms FH.P84S.Interior.cut0
#print axioms FH.P84S.Interior.cut1
#print axioms FH.P84S.Interior.closed
