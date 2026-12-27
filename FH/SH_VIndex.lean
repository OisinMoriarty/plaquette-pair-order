/-
  The three-coordinate array used for vector fields and the three
  natural-number coordinates used by CubeField describe the same mesh.
-/
import FH.SH_VApprox
import FH.SH_D17a
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def key {n : ℕ} (k : Cx n) : K3 := ((k 0:ℕ),(k 1:ℕ),(k 2:ℕ))
def ix (k : K3) : Index := ![k.1,k.2.1,k.2.2]

theorem ix_key {n : ℕ} (k : Cx n) : ix (key k) = fun i => (k i:ℕ) := by
  funext i
  fin_cases i <;> rfl

theorem key_inj {n : ℕ} : Function.Injective (key (n := n)) := by
  intro x y he
  have h := congrArg ix he
  rw [ix_key,ix_key] at h
  exact funext fun i => Fin.ext (congrFun h i)

theorem key_mem {n : ℕ} (k : Cx n) : key k ∈ cubes n :=
  mem_cubes.2 ⟨(k 0).2,(k 1).2,(k 2).2⟩

theorem key_surj {n : ℕ} {k : K3} (h : k ∈ cubes n) : ∃ x : Cx n, key x = k := by
  obtain ⟨a,b,c⟩ := mem_cubes.1 h
  exact ⟨![⟨k.1,a⟩,⟨k.2.1,b⟩,⟨k.2.2,c⟩],rfl⟩

theorem key_sum {n : ℕ} (f : K3 → ℝ) : ∑ k ∈ cubes n, f k = ∑ x : Cx n, f (key x) := by
  have he : cubes n = Finset.univ.image (key (n := n)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,rfl⟩ := key_surj hx
      exact Finset.mem_image_of_mem key (Finset.mem_univ k)
    · intro hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hx
      exact key_mem k
  rw [he,Finset.sum_image (key_inj (n:=n)).injOn]

def side (φ : Table) (k : K3) (f : FH.Face) : ℝ :=
  FHE.sg (fc' f).2 * φ (fc' f).1 (if (fc' f).2 then up (ix k) (fc' f).1 else ix k)

theorem side_match (φ : Table) (k : K3) :
    side φ k .x1hi = -side φ (k.1+1,k.2.1,k.2.2) .x1lo ∧
    side φ k .x2hi = -side φ (k.1,k.2.1+1,k.2.2) .x2lo ∧
    side φ k .thi = -side φ (k.1,k.2.1,k.2.2+1) .tlo := by
  simp [side,FHE.sg,fc']
  constructor
  · congr 1
    funext i
    fin_cases i <;> rfl
  constructor <;> congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem side_bal {n : ℕ} {φ : Table} (hb : balanced n φ) {k : K3} (hk : k ∈ cubes n) :
    ∑ f, side φ k f = 0 := by
  obtain ⟨x,rfl⟩ := key_surj hk
  have h := hb (ix (key x)) (by rw [ix_key]; exact fun i => (x i).2)
  rw [show (Finset.univ : Finset FH.Face) = {.x1lo,.x1hi,.x2lo,.x2hi,.tlo,.thi} by decide]
  rw [Fin.sum_univ_three] at h
  simp [side,FHE.sg,fc']
  linarith only [h]

theorem side_edge (n a b : ℕ) (f : FH.Face) :
    (if (fc' f).2 then up (ix (cubeAt f n a b)) (fc' f).1 else ix (cubeAt f n a b)) =
      Fin.insertNth (α := fun _ => ℕ) (fc' f).1 (if (fc' f).2 then 2^n else 0) ![a,b] := by
  have e : 2^n - 1 + 1 = (2:ℕ)^n := Nat.sub_add_cancel Nat.one_le_two_pow
  funext i
  cases f <;> fin_cases i <;> first | rfl | exact e

theorem side_bdry {n : ℕ} {l : FluxSys_D} {φ : Table} (hn : normal n (toF l) φ)
    {T : FH.Tile} (hT : T ∈ tilesAt n) :
    side φ (cubeAt T.f n T.k1 T.k2) T.f = 4^n * l T := by
  obtain ⟨f,m,a,b⟩ := T
  obtain ⟨hm,ha,hb⟩ := FHE.mem_ta.1 hT
  change m = n at hm
  subst m
  change side φ (cubeAt f n a b) f = 4^n * l ⟨f,n,a,b⟩
  unfold side
  rw [side_edge]
  have h := hn (fc' f) ![a,b] (by intro i; fin_cases i; exact ha; exact hb)
  refine h.trans ?_
  change 4^n * lx (toF l) n (fc' f) a b = _
  rw [lx,dif_pos ⟨ha,hb⟩]
  simp [toF,tl,fc_fc']

#print axioms key_sum
#print axioms side_match
#print axioms side_bal
#print axioms side_bdry
end FH.QG.SH.VF
