import FH.D84G_Thermal
import FH.HX_TO
import FH.PB_A16e

/-! Uniform operator bound on the ordinary zero-field rate. The two
endpoints are projected to success on both layers. -/
open Matrix FH.HI FH.HX
noncomputable section
namespace FH.HR.D84G

variable {S : Type} [Fintype S] [DecidableEq S] {D : Local}

def success (D : Local) (X : Finset S) :=
  l1 (D.PX X) * l2 (D.PX X)

def hop (D : Local) (x y : S) := (D.bF y)ᴴ * D.bF x

/-- Both directions of one ordinary exchange bond, with factor 1/2. -/
def rateAt (D : Local) (x y : S) :=
  success D {x,y} * ((1/2:ℂ) • two (hop D x y + (hop D x y)ᴴ)) * success D {x,y}

theorem success_herm (D : Local) (X : Finset S) : Herm (success D X) := by
  unfold Herm success
  rw [conjTranspose_mul, FH.PB.k12]
  unfold l1 l2
  rw [conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, PX_herm D X]

theorem rateAt_herm (D : Local) (x y : S) : Herm (rateAt D x y) := by
  have hh : Herm (hop D x y + (hop D x y)ᴴ) := by
    rw [Herm, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  unfold Herm rateAt
  rw [conjTranspose_mul, conjTranspose_mul, success_herm D _, conjTranspose_smul,
    two_herm hh, show star (1/2:ℂ) = 1/2 by simp, ← mul_assoc]

private theorem op_product {n : Type} [Fintype n] [DecidableEq n]
    {U V : Matrix n n ℂ} {a b : ℝ} (hu : opN U ≤ a) (hv : opN V ≤ b) :
    opN (U * V) ≤ a * b :=
  (opN_mul U V).trans (mul_le_mul hu hv (opN_nonneg _) ((opN_nonneg _).trans hu))

theorem success_le (hD : D.Good) (X : Finset S) : opN (success D X) ≤ 1 := by
  have h := PX_le1 hD X
  exact (op_product ((Pm.opN_l1 _).trans h) ((Pm.opN_l2 _).trans h)).trans (by norm_num)

theorem hop_le (hD : D.Good) (x y : S) : opN (hop D x y) ≤ 1 :=
  (op_product ((opN_star_le _).trans (bF_opN hD y)) (bF_opN hD x)).trans (by norm_num)

theorem rateAt_le (hD : D.Good) (x y : S) : opN (rateAt D x y) ≤ 2 := by
  let A := hop D x y + (hop D x y)ᴴ
  have hh := hop_le hD x y
  have ha : opN A ≤ 2 := (opN_add _ _).trans
    ((add_le_add hh ((opN_star_le _).trans hh)).trans (by norm_num))
  have ht : opN (two A) ≤ 4 := (opN_add _ _).trans
    ((add_le_add ((Pm.opN_l1 _).trans ha) ((Pm.opN_l2 _).trans ha)).trans (by norm_num))
  have hs : opN ((1/2:ℂ) • two A) ≤ 2 := by
    refine (opN_smul' _ _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans ?_)
    norm_num
  have hp := success_le hD ({x,y} : Finset S)
  exact (op_product (op_product hp hs) hp).trans (by norm_num)

variable {L : ℕ} [NeZero L]

def rate (D : Local) (e : Link L) : Doubled L := rateAt D e.fst e.snd

theorem rate_herm (D : Local) (e : Link L) : Herm (rate D e) := rateAt_herm D _ _

theorem rate_le (hD : D.Good) (e : Link L) : opN (rate D e) ≤ 2 := rateAt_le hD _ _

#print axioms success_herm
#print axioms rateAt_herm
#print axioms success_le
#print axioms hop_le
#print axioms rateAt_le
#print axioms rate_herm
#print axioms rate_le

end FH.HR.D84G
