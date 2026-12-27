/-
  Half-open laminate cubes and the open cubes used by interpolation
  coincide up to volume-null sets. A strict refinement of an interior
  cube misses the two outermost layers.
-/
import FH.SH_VPrice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


open FH.K
def block {n : ℕ} (k : Cx n) : Cu := (n,key k)
theorem block_ix {n : ℕ} (k : Cx n) : K.ix (block k) = fun i => (k i:ℕ) := ix_key k
theorem block_vd {n : ℕ} (k : Cx n) : vd (block k) := by
  intro i
  rw [block_ix]
  exact (k i).2
theorem block_mem {n : ℕ} (k : Cx n) : block k ∈ lev n := mem_lev.2 ⟨rfl,block_vd k⟩

theorem block_surj {n : ℕ} {p : Cu} (h : p ∈ lev n) : ∃ k : Cx n, block k = p := by
  obtain ⟨rfl,hp⟩ := mem_lev.1 h
  exact ⟨fun i => ⟨K.ix p i,hp i⟩,rfl⟩

theorem block_inj {n : ℕ} : Function.Injective (block (n:=n)) :=
  fun _ _ h => key_inj (congrArg Prod.snd h)

theorem block_sum {n : ℕ} (f : Cu → ℝ) : ∑ p ∈ lev n, f p = ∑ x : Cx n, f (block x) := by
  have he : lev n = Finset.univ.image (block (n := n)) := by
    ext x
    constructor
    · intro hx
      obtain ⟨k,rfl⟩ := block_surj hx
      exact Finset.mem_image_of_mem block (Finset.mem_univ k)
    · intro hx
      obtain ⟨k,_,rfl⟩ := Finset.mem_image.1 hx
      exact block_mem k
  rw [he,Finset.sum_image (block_inj (n:=n)).injOn]

theorem dy_eq (p : Cu) : dyCube p = hc p.1 (K.ix p) := by
  ext x
  exact K.mem_dy
theorem dy_meas (p : Cu) : MeasurableSet (dyCube p) := by rw [dy_eq];exact meas_hc _ _
theorem dy_ae {n : ℕ} (k : Cx n) : cell n k =ᵐ[volume] dyCube (block k) := by
  rw [dy_eq,block_ix]
  exact oc_hc _ _
theorem cell_in {n : ℕ} {k : Cx n} {x : V} (h : x ∈ cell n k) : x ∈ dyCube (block k) := by
  rw [dy_eq,block_ix]
  exact fun i => ⟨(h i).1.le,(h i).2⟩
theorem dy_whole {n : ℕ} {k : Cx n} {x : V} (h : x ∈ dyCube (block k)) : x ∈ whole n k := by
  rw [dy_eq,block_ix] at h
  exact fun i => ⟨(h i).1,(h i).2.le⟩
theorem dy_vol (p : Cu) : volume (dyCube p) = FHE.er (wt p.1) := by
  rw [dy_eq, ← measure_congr (oc_hc _ _)]
  exact vol_oc _ _
theorem cs_one (n : ℕ) : K.cs 1 n = wt n := by
  unfold K.cs wt
  rw [show 2+(1:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,inv_pow,← pow_mul,mul_comm,pow_mul]
  norm_num

def inside {n : ℕ} (k : Cx n) := ∀ i, 2 ≤ (k i:ℕ) ∧ (k i:ℕ)+3 ≤ 2^n

theorem deep {n : ℕ} {k : Cx n} {p : Cu} (hp : nb p) (hj : p.1 < n)
    (hs : dyCube (block k) ⊆ dyCube p) : inside k := by
  intro i
  have a := mem_dy'.1 (hs (corner_mem (block k))) i
  have e : K.ix p i = (k i:ℕ) / 2 ^ (n-p.1) := by
    rw [← a.2,floor_desc hj.le]
    unfold corner
    rw [block_ix]
    change ⌊((k i:ℕ):ℝ) / 2^n * 2^n⌋₊ / _ = _
    rw [div_mul_cancel₀ _ (two_pos' _).ne',Nat.floor_natCast]
  have b := hp.1 i
  have c := hp.2 i
  have v : K.ix p i + 2 ≤ 2^p.1 := by omega
  have d : 2 ≤ 2^(n-p.1) := by
    exact Nat.le_self_pow (by omega : n-p.1 ≠ 0) _
  have d0 : 0 < 2^(n-p.1) := by positivity
  have g : 2^n = 2^p.1 * 2^(n-p.1) := by rw [← pow_add];congr 1;omega
  rw [e] at v c
  have y := Nat.mul_le_mul_right (2^(n-p.1)) v
  rw [← g, Nat.add_mul] at y
  have z := Nat.mod_add_div (k i:ℕ) (2^(n-p.1))
  have z' := Nat.mod_lt (k i:ℕ) d0
  have l := Nat.mul_le_mul_right (2^(n-p.1)) (show 1 ≤ (k i:ℕ)/2^(n-p.1) by omega)
  rw [Nat.mul_comm (2^(n-p.1))] at z
  rw [one_mul] at l
  omega

#print axioms block_sum
#print axioms dy_vol
#print axioms deep
end FH.QG.SH.VF
