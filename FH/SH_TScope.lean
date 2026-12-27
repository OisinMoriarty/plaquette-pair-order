/-
  Only interior balance is needed. The support allowance in each tangential coordinate is twice the depth.
-/
import FH.SH_TStrip
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

def at3 (i j k : ℕ) := i • X + j • Y + k • Z

def Local (μ : Mean) (S : Finset Pos) (F : Field) (P : Sheet) (n a b : ℕ) : Prop :=
  ∀ fl, μ.live fl → ∀ p ∈ S, ∀ i, i < n → ∀ j, j < a + 2*n → ∀ k, k < b + 2*n →
    F.src fl (p + at3 i j k) = P fl (p + at3 i j k)

theorem Local.down (h : Local μ S F P n a b) (hm : m ≤ n) :
    Local μ S F P m a b := by
  intro fl hf p hp i hi j hj k hk
  exact h fl hf p hp i (by omega) j (by omega) k (by omega)

theorem Local.pins_eq (h : Local μ S F P n a b) {fl : FreeList} (hf : μ.live fl)
    {p : Pos} (hp : p ∈ S) (A B j k : ℕ)
    (hu : j + u + A ≤ a + 2*n) (hv : k + v + B ≤ b + 2*n) :
    pins n u v A B F.src fl (p+at3 0 j k) = pins n u v A B P fl (p+at3 0 j k) := by
  simp only [pins,sample,mix_apply,drift_eval,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,plate,roll_apply]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i hi => ?_)
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun l hl => ?_)
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun m hm => ?_)
  refine Finset.sum_congr rfl fun s hs => Finset.sum_congr rfl fun t ht =>
    Finset.sum_congr rfl fun d hd => ?_
  simp only [Finset.mem_range] at hi hl hm hs ht hd
  have he : p + at3 0 j k + i • Y + l • Z + s • X + t • Y + d • Z =
      p + at3 s (j+i+t) (k+l+d) := by
    simp only [at3,add_smul,zero_smul];abel
  rw [he]
  exact h fl hf p hp s (by omega) _ (by omega) _ (by omega)

theorem Local.at_prism (h : Local μ S F P n a b) (hn : 0 < n) {fl : FreeList}
    (hf : μ.live fl) {p : Pos} (hp : p ∈ S) (A B j k : ℕ)
    (hu : j + u + A ≤ a + 2*n) (hv : k + v + B ≤ b + 2*n) :
    sample u v (plate A B F.nx) fl (p+at3 0 j k) =
      prism F P n u v A B fl (p+at3 0 j k) := by
  rw [prism_eq F hn]
  simp only [prism,Pi.sub_apply,h.pins_eq hf hp A B j k hu hv]

theorem Local.center (h : Local μ S F P n a b) (hn : 0 < n) {fl : FreeList}
    (hf : μ.live fl) {p : Pos} (hp : p ∈ S) :
    sm n a b F.nx fl p = prism F P n n n a b fl p := by
  simpa [at3,sm] using h.at_prism (u:=n) (v:=n) hn hf hp a b 0 0 (by omega) (by omega)

#print axioms Local.center
end FH.QG.SH.MF.Tr
