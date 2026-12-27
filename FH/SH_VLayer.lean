/-
  Discrete balances and boundary traces for the concrete FHE.W0 and
  FHE.Wi from HX_WC, after any number of dyadic refinements.
-/
import FH.SH_VRefine
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


def base (l : Flux) : Table := fun i k =>
  if k i = 0 then -lx l 0 (i,false) 0 0 else lx l 0 (i,true) 0 0
def step (l : Flux) (n : ℕ) : Table := pW (2^(n+1)) (Rl l n)
def layers (l : Flux) : ℕ → Table
  | 0 => base l
  | n+1 => rf (layers l n) + step l n

theorem base_bal {l : Flux} (ht : FHE.tot l = 0) : balanced 0 (base l) := by
  intro k hk
  have z : ∀ i, k i = 0 := fun i => by have := hk i; simp only [pow_zero] at this; omega
  have : FHE.tot l = ∑ i : Fin 3, (lx l 0 (i,true) 0 0 + lx l 0 (i,false) 0 0) := by
    unfold FHE.tot
    rw [Finset.sum_congr rfl fun P _ => (lx_eq l P).symm, sum_Dy fun F a b => lx l 0 F a b,
        Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    simp
  rw [← ht, this]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [base,up_self,z]

theorem base_bd (l : Flux) : normal 0 l (base l) := by
  intro F q hq
  have z : ∀ j, q j = 0 := fun j => by have := hq j; simp only [pow_zero] at this; omega
  obtain ⟨i,b⟩ := F
  cases b <;> simp [signed,base,z,sg]

theorem step_bal {l : Flux} (hl : FHE.Additive l) (n : ℕ) : balanced (n+1) (step l n) := by
  intro k hk
  unfold step
  rw [pow_succ'] at hk ⊢
  exact pW_div (Rl_block hl n) hk

theorem step_bd (l : Flux) (n : ℕ) (F : FHE.Face) (q : Fin 2 → ℕ) :
    signed (n+1) (step l n) F q = Rl l n F (q 0) (q 1) := by
  unfold signed step
  rw [pow_succ']
  exact pW_bd Nat.one_le_two_pow F q

theorem layers_bal {l : Flux} (hl : FHE.Additive l) (ht : FHE.tot l = 0) (n : ℕ) :
    balanced n (layers l n) := by
  induction n with
  | zero => exact base_bal ht
  | succ n ih =>
    intro k hk
    refine Eq.trans (b := (∑ i, (rf (layers l n) i (up k i) - rf (layers l n) i k))
      + ∑ i, (step l n i (up k i) - step l n i k)) ?_ ?_
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [layers,Pi.add_apply]
      ring
    · rw [rf_bal ih k hk,step_bal hl n k hk,add_zero]

theorem layers_bd (l : Flux) (n : ℕ) : normal n l (layers l n) := by
  induction n with
  | zero => exact base_bd l
  | succ n ih =>
    intro F q hq
    have hd : ∀ j, q j / 2 < 2^n := fun j => by
      have := hq j
      rw [pow_succ] at this
      omega
    rw [layers,show signed (n+1) (rf (layers l n) + step l n) F q =
      signed (n+1) (rf (layers l n)) F q + signed (n+1) (step l n) F q by
        simp [signed,mul_add],rf_signed,step_bd,ih F _ hd,Rl]
    ring

theorem layers_realizes (l : Flux) (n : ℕ) :
    realizes n (Uj W0 Wi l n) (layers l n) := by
  induction n with
  | zero =>
    intro k x _
    simp [Uj,W0,layers]
    rfl
  | succ n ih =>
    intro k x hx
    rw [Uj_succ, layers]
    change Uj W0 Wi l n x + Wi n l x = _
    rw [refine_rt ih k x hx]
    have a := RT_lin (n+1) (rf (layers l n)) (step l n) 1 x
    simp only [one_smul,one_mul] at a
    exact a.symm

#print axioms layers_bal
#print axioms layers_bd
#print axioms layers_realizes
end FH.QG.SH.VF
