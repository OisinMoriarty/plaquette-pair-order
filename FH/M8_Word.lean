/-
The temporal palette gives mobile end words. Its discrepancy together with the estimate of the total number of prescribed actions controls the inventory at every group boundary.
-/
import FH.M8_Ports
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open FH.QG FH.Fin FH.T8
variable {Pal : Palette} {c : DConst} {a : Face → ℝ}

def faceWord (lam : Record) (f : Face) := if f = .tlo then lam.wlo else lam.whi

theorem inventory (h : Size P Q) (hd : D1 P c) (reg : Regular Pal P Q lam a)
    (ha : ∀ f, |a f| ≤ 1 / 512) {f : Face} (hf : f.temporal = true) :
    |(count Q.sites (faceWord lam f) : ℝ) - Q.sites.card| ≤ (Q.sites.card:ℝ) / 16 := by
  let n := (count Q.sites (faceWord lam f) : ℝ)
  let m := (Q.sites.card : ℝ)
  have hz := no_ends reg hf
  have eq : |flux P Q lam (root f)| = |n - P.ν * m| := by
    have ss : (root f).sites Q = Q.sites := FH.sites_top Q f hf
    cases f <;> simp [Face.temporal] at hf <;>
      simp only [flux,root] <;>
      simp [root,n,m,faceWord,NP,sumDn,FH.sites_top] at hz ss ⊢
    all_goals simp [ss,hz] <;> exact abs_sub_comm _ _
  have rr := (reg.face f).r1 (root f) (top_all P.B f) rfl
  have z1 := abs_add_le (flux P Q lam (root f) - a f * (root f).width Q ^ 2) (a f * (root f).width Q ^ 2)
  rw [sub_add_cancel,eq,abs_mul,abs_of_nonneg (sq_nonneg ((root f).width Q))] at z1
  have wid : (root f).width Q = Q.s := by simp [root,Tile.width]
  rw [wid] at rr z1
  have hw := mul_le_mul_of_nonneg_right (ha f) (sq_nonneg Q.s)
  have hv := mul_le_mul_of_nonneg_right hd.nu (show 0 ≤ m by unfold m; positivity)
  have hh : |n - m| ≤ |n - P.ν * m| + |P.ν - 1| * m := by
    have := abs_add_le (n - P.ν * m) ((P.ν - 1) * m)
    rw [show n - P.ν * m + (P.ν - 1) * m = n - m by ring, abs_mul,abs_of_nonneg
      (show 0 ≤ m by unfold m; positivity)] at this
    exact this
  change |n - m| ≤ m / 16
  have hlow : Q.s ^ 2 / 2 ≤ m := h.low
  nlinarith [h.side]

theorem mobile (h : Size P Q) (hd : D1 P c) (reg : Regular Pal P Q lam a)
    (ha : ∀ f, |a f| ≤ 1 / 512) {f : Face} (hf : f.temporal = true) :
    Mobile Q.sites (faceWord lam f) := by
  obtain ⟨π,pp⟩ := (reg.face f).tem hf _ (root_mem h f) rfl
  have ss : (root f).sites Q = Q.sites := FH.sites_top Q f hf
  unfold NP at pp
  rw [ss] at pp
  let w := faceWord lam f
  let N := count Q.sites w
  have hp : |(N:ℝ) - Q.sites.card| ≤ (Q.sites.card:ℝ) / 2 :=
    (inventory h hd reg ha hf).trans (by linarith [Nat.cast_nonneg (α := ℝ) Q.sites.card])
  have ok : Mobile Q.sites (Pal.tw Q.sites N π) :=
    (Pal.tw_ok (Q.x1,Q.x2) Q.L1 Q.L2 N π h.l1 h.l2 hp).2.2
  have eq : ∀ x ∈ Q.sites, w x = Pal.tw Q.sites N π x := pp
  change Mobile Q.sites w
  rcases ok with ⟨x,hx,b⟩|⟨x,hx,y,hy,d,s,t⟩
  · exact .inl ⟨x,hx,by rw [eq x hx];exact b⟩
  · exact .inr ⟨x,hx,y,hy,d,by rw [eq x hx];exact s,by rw [eq x hx,eq y hy];exact t⟩

theorem drift (l : List Action) : |(sumDn l : ℝ)| ≤ 2 * l.length := by
  induction l with
  | nil => simp [sumDn]
  | cons b l ih =>
    have z : |b.u.dn| ≤ 2 := by unfold Unit1.dn;cases b.u.a' <;> cases b.u.a <;> decide
    have z' : |(b.u.dn:ℝ)| ≤ 2 := by exact_mod_cast z
    rw [show sumDn (b::l) = b.u.dn + sumDn l by simp [sumDn], Int.cast_add,List.length_cons,Nat.cast_add,Nat.cast_one]
    exact (abs_add_le _ _).trans (by linarith)

end FH.M8
