/-
FH.E9_Law. Uniform coercivity, strict monotonicity and the Lipschitz flux bound.
-/
import FH.E9_Prox
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

theorem monotone_pair (hp : Sub q p x) (hr : Sub q r y) : 0 ≤ dot (x-y) (p-r) := by
  have m := hp r
  have k := hr p
  rw [dot_sub] at m k
  rw [dot_sub_left,dot_sub,dot_sub];linarith

theorem resid (h : E1 q 1 ω) (hk : 0 < K) (p r : V) :
    sq ((p-closeAt q K p)-(r-closeAt q K r)) ≤ sq (p-r) := by
  let a := closeAt q K p
  let b := closeAt q K r
  have hz : 0 ≤ dot ((2*K) • (p-a) - (2*K) • (r-b)) (a-b) :=
    monotone_pair (prox h hk.le p) (prox h hk.le r)
  rw [←smul_sub,dot_smul_left] at hz
  have g := nonneg_of_mul_nonneg_right hz (by positivity : 0 < 2*K)
  have e : p-r = (p-a-(r-b))+(a-b) := by abel
  conv_rhs => rw [e,sq_add]
  change sq (p-a-(r-b)) ≤ _
  linarith [sq_nn (a-b)]

theorem convex_support (g : ∀ x, Sub F x (A x)) : ConvexOn ℝ Set.univ F := by
  refine ⟨convex_univ,fun x _ y _ s t hs ht he => ?_⟩
  let b := s • x + t • y
  have u := g b x
  have v := g b y
  rw [dot_sub] at u v
  have w : dot (A b) b = s*dot (A b) x + t*dot (A b) y := by
    conv_lhs => arg 2;unfold b
    rw [dot_add,dot_smul,dot_smul]
  change F b ≤ s * F x + t * F y
  have k := congrArg (· * (F b - dot (A b) b)) he
  linarith only [k,w,mul_le_mul_of_nonneg_left u hs,mul_le_mul_of_nonneg_left v ht]

structure Law (C : ℝ) (F : V → ℝ) (A : V → V) (t L : ℝ) : Prop where
  data : E1 F (1/2) C
  pos : 0 < t
  bound : 0 < L
  touch : ∀ p r, F p + dot (A p) (r-p) + t*sq (r-p) ≤ F r
  lip : ∀ p r, sq (A p-A r) ≤ L*sq (p-r)

def energy (q : V → ℝ) (K t : ℝ) (p : V) := objVal q K p + t*sq p
def flux (q : V → ℝ) (K t : ℝ) (p : V) := slope q K p + (2*t) • p

theorem support (h : E1 q 1 ω) (hk : 0 ≤ K) (t : ℝ) (p r : V) :
    energy q K t p + dot (flux q K t p) (r-p) + t*sq (r-p) ≤ energy q K t r := by
  rw [energy,energy,flux,dot_add_left,dot_smul_left,dot_sub p,dot_self,
    sq_sub,dot_comm r p]
  linarith only [tangent h hk p r]

theorem envelope (h : E1 q 1 ω) (hk : 1 ≤ K) (ht : 0 < t) (hl : t ≤ 1) :
    Law (ω+1) (energy q K t) (flux q K t) t (2*(2*K)^2+2*(2*t)^2) := by
  have hK := zero_lt_one.trans_le hk
  have s := support h hK.le t
  refine ⟨⟨by norm_num,convex_support (A:=flux q K t) (fun p r =>
    (le_add_of_nonneg_right (mul_nonneg ht.le (sq_nn _))).trans (s p r)),?_,?_⟩,
    ht,by positivity,s,?_⟩
  · intro p
    let b := closeAt q K p
    have m := quad_bound (p-b) b
    rw [sub_add_cancel] at m
    change 1/2*sq p ≤ q b + K*sq (p-b) + t*sq p
    linarith only [m,h.lo b,mul_le_mul_of_nonneg_right hk (sq_nn (p-b)),
      mul_nonneg ht.le (sq_nn p)]
  · intro p
    have m := least h hK.le p p
    rw [obj,sub_self,sq_zero',mul_zero,add_zero] at m
    unfold energy
    linarith only [m,h.hi p,mul_le_mul_of_nonneg_right hl (sq_nn p)]
  · intro p r
    unfold flux slope
    rw [add_sub_add_comm,←smul_sub,←smul_sub]
    apply (quad_bound _ _).trans
    rw [sq_smul,sq_smul]
    linarith only [mul_le_mul_of_nonneg_left (resid h hK p r) (sq_nonneg (2*K))]

#print axioms envelope
end FHE.Interior
