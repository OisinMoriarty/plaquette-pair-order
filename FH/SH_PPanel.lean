/-
  Use the F8 grid and its residual strip score, charging the discarded flags and crossing rates by the actual seam areas.
-/
import FH.SH_PPack
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}

def toll (P : Params) : ℝ := 4 * packC P + 3 * (16 + 4224 * P.τ)

theorem toll_nn (P : Params) : 0 ≤ toll P := by
  have := packC_nn P
  have := P.hτ
  unfold toll; positivity

abbrev Ix := ℕ × ℕ × ℕ

structure Panel (Q : Box) (u : ℕ) where
  I : Finset Ix
  B : Ix → Box
  S : Set ℝ
  Cs : Finset Site
  dv : Dv I B Q S
  block : ∀ i ∈ I, Block (B i) u
  crosses : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr I B t ev → ev ∈ evs Cs
  rem : ∑ i ∈ I, score (B i) u ≤ score Q (2*(u:ℝ))
  fee : ∀ c : Case, c.P.ε₀ ≤ 1 →
    cutFee c I B Q Cs (4 * packC c.P * (Q.vol/u)) ≤ toll c.P * (Q.vol/u)

set_option maxHeartbeats 1200000 in
theorem panel (hu : (1:ℝ) ≤ u) (hq : Large Q u) : Nonempty (Panel Q u) := by
  classical
  have p : (0:ℝ) < u := by linarith
  obtain ⟨I,x,a,h1,e1⟩ := axisZ Q.x1 p hq.1
  obtain ⟨J,y,b',h2,e2⟩ := axisZ Q.x2 p hq.2.1
  obtain ⟨K,t,c,S,h3,e3⟩ := axisR Q.t0 hu hq.2.2
  let T := I ×ˢ (J ×ˢ K)
  let V := fun i : ℕ × ℕ × ℕ =>
    (⟨x i.1,y i.2.1,a i.1,b' i.2.1,t i.2.2,if i.2.2 ∈ K then c i.2.2 else 1,
      u,⟨(x i.1,y i.2.1),false,false,false⟩,by
        split_ifs with hk
        · exact one_pos.trans_le (h3.one _ hk)
        · exact one_pos⟩ : Box)
  have hV : IsP V I J K x a y b' t c :=
    fun i hi => ⟨rfl,rfl,rfl,rfl,rfl,if_pos (Finset.mem_product.mp (Finset.mem_product.mp hi).2).2⟩
  have v : ∀ i ∈ T, Block (V i) u := by
    intro i hi
    obtain ⟨i1,ir⟩ := Finset.mem_product.mp hi
    obtain ⟨i2,i3⟩ := Finset.mem_product.mp ir
    obtain ⟨_,a1,_,a2,_,a3⟩ := hV i hi
    have s1 := e1.sz i.1 i1
    have s2 := e2.sz i.2.1 i2
    have s3 := e3.sz i.2.2 i3
    refine ⟨?_,?_,rfl,rfl⟩
    · unfold Large; rw [a1,a2,a3];exact ⟨s1.1,s2.1,s3.1⟩
    · rw [a1,a2,a3];exact ⟨s1.2,s2.2,s3.2⟩
  refine ⟨⟨T,V,S,Csite I J x a y b' Q,prod_dv h1 h2 h3 hV,v,Csite_ok h1 h2 h3 hV,
    score_sum h1 h2 h3 hV e1 e2 e3,?_⟩⟩
  intro C hs
  have hτ := C.P.hτ
  have n1 := bd_sum8 h1 h2 h3 hV
  have n2 := ev_sum8 (Q:=Q) (J1:=I) (J2:=J) (J3:=K) (lo1:=x) (l1:=a) (lo2:=y) (l2:=b')
  have n3 := wd_sum8 h1 h2 h3 hV
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hs).trans n1
  rw [show Q.t1-Q.t0 = Q.len from by unfold Box.t1;ring] at n2
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 8 * C.P.τ by positivity)
  have m3 := cost_le Q p e1.cnt e2.cnt e3.cnt
  have m4 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 16 + 4224*C.P.τ by positivity)
  unfold cutFee margin toll T
  linarith only [m1,m2,m4,n3]

#print axioms panel
end FH.QG.SH.MF
