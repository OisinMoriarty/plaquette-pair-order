/-
  The exact CubeField used in D.17, with an explicit local bound
  on its squared anchors, including the next boundary level.
-/
import FH.SH_VDebt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def encode {n : ℕ} {X : Type} [Zero X] (u : Cx n → X) (k : K3) : X :=
  if h : ∃ x, key x = k then u h.choose else 0

theorem encode_key {n : ℕ} {X : Type} [Zero X] (u : Cx n → X) (k : Cx n) :
    encode u (key k) = u k := by
  have h : ∃ x : Cx n, key x = key k := ⟨k,rfl⟩
  rw [encode,dif_pos h,key_inj h.choose_spec]

def anchor (n : ℕ) (l : FluxSys_D) (φ : Table) : K3 → ℝ :=
  encode (fun k : Cx n => Real.sqrt ((4 * err (RT n φ) k 0 + debt n l (key k)) / wt n))

theorem anchor_pay {n : ℕ} (l : FluxSys_D) (φ : Table) (k : Cx n) :
    anchor n l φ (key k) ^ 2 / 8^n = 4 * err (RT n φ) k 0 + debt n l (key k) := by
  rw [anchor,encode_key,Real.sq_sqrt (div_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (err_nn ..)) (debt_nn ..)) (wt_pos n).le)]
  unfold wt
  field_simp

theorem anchor_ge {n : ℕ} (l : FluxSys_D) (φ : Table) (k : Cx n) {x : ℝ}
    (h : wt n * x^2 ≤ 4 * err (RT n φ) k 0 + debt n l (key k)) :
    x ≤ anchor n l φ (key k) := by
  rw [anchor,encode_key]
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ (wt_pos n)).2 ((mul_comm _ _).le.trans h))

theorem table_field {l : FluxSys_D} {n : ℕ} {φ : Table}
    (hb : balanced n φ) (hn : normal n (toF l) φ) :
    CubeField l n (side φ) (anchor n l φ) := by
  refine ⟨fun k _ _ => (side_match φ k).1,fun k _ _ => (side_match φ k).2.1,
    fun k _ _ => (side_match φ k).2.2,fun _ hk => side_bal hb hk,
    fun _ hT => side_bdry hn hT,?_,?_⟩
  · intro k hk f
    obtain ⟨i,rfl⟩ := key_surj hk
    refine anchor_ge _ _ _ ?_
    rw [sq_abs]
    have e : f.dot 0 = 0 := by cases f <;> simp [FH.Face.dot]
    have he := side_err i φ 0 f
    rw [e,sub_zero] at he
    exact he.trans (le_add_of_nonneg_right (debt_nn ..))
  · intro T hT
    change _ ≤ anchor n l φ (atParent n T)
    obtain ⟨i,hi⟩ := key_surj (at_mem hT)
    rw [← hi]
    refine anchor_ge _ _ _ ?_
    rw [hi]
    exact (debt_pay l hT).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (err_nn ..)))

theorem close_sides {n : ℕ} (φ : Table) (k : Cx n) (v : V)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : 4 * err (RT n φ) k v ≤ wt n * δ^2) :
    ∀ f, |side φ (key k) f - f.dot v| ≤ δ := by
  intro f
  exact abs_le.2 <| abs_le_of_sq_le_sq' (le_of_mul_le_mul_left ((side_err k φ v f).trans h) (wt_pos n)) hδ

#print axioms anchor_pay
#print axioms table_field
#print axioms close_sides
end FH.QG.SH.VF
