import FH.P84T_Admit
import FH.P84T_Relay
import FH.P84A_Observed
import FH.P84A_Blind
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical FH.HX.Cu FH.QG.SH.MF
open FH.P84A (recordT)
variable {d J k : ℕ} {G : FHG.Graph} {V : Box} {ℓ : List Ev}
  {X : Type} [Fintype X]

def unroll (f : FreeList) := lst f.2.1 f.2.2
def pack (ℓ : List Ev) : FreeList := ⟨ℓ.length,fun i => (ℓ.get i).1,fun i => (ℓ.get i).2⟩

theorem unroll_inj : Function.Injective unroll := by
  rintro ⟨n,t,e⟩ ⟨m,s,f⟩ h
  change lst t e = lst s f at h
  have y := congrArg List.length h
  simp only [lst,List.length_ofFn] at y
  subst m
  have v := List.ofFn_injective h
  have a : t = s := funext fun i => congrArg Prod.fst (congrFun v i)
  have b : e = f := funext fun i => congrArg Prod.snd (congrFun v i)
  rw [a,b]

theorem unroll_pack (ℓ : List Ev) : unroll (pack ℓ) = ℓ := by
  change List.ofFn ℓ.get = ℓ
  exact List.ofFn_get _

@[simp] theorem pack_lst (t : Fin k → ℝ) (e : Fin k → FreeEvent) :
    pack (lst t e) = ⟨k,t,e⟩ := unroll_inj (unroll_pack _)

def path (d J : ℕ) (G : FHG.Graph) (i : PA.KT d) (ℓ : List Ev) : FHG.THist :=
  ⟨d,J,FHG.perW i,G,pack ℓ⟩

theorem path_lst (d J : ℕ) (G : FHG.Graph) (i : PA.KT d)
    (t : Fin k → ℝ) (e : Fin k → FreeEvent) :
    path d J G i (lst t e) = recordT d J G i t e := by rw [path,pack_lst];rfl

theorem borel_sum (f : X → Pay) (h : ∀ x, Borel (f x)) :
    Borel (fun ℓ => ∑ x, f x ℓ) := fun n e => Finset.measurable_sum _ fun x _ => h x n e

theorem mass_finite (V : Box) (f : X → Pay) (h : ∀ x, Borel (f x)) :
    mass V (fun ℓ => ∑ x, f x ℓ) = ∑ x, mass V (f x) := by
  simp only [mass_eq]
  have z (g : X → ℝ≥0∞) : (∑ x,g x) = ∑' x,g x := (tsum_fintype g).symm
  rw [z (fun x => ∑' n, ∑' e : Fin n → FreeEvent, ∫⁻ t in simplex V n, f x (lst t e))]
  rw [ENNReal.tsum_comm (f:=fun x n =>
    ∑' e : Fin n → FreeEvent, ∫⁻ t in simplex V n, f x (lst t e))]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_comm (f:=fun x e => ∫⁻ t in simplex V n, f x (lst t e))]
  refine tsum_congr fun e => ?_
  rw [tsum_fintype]
  exact lintegral_finset_sum _ (fun x _ => h x n e)

theorem path_borel {f : FHG.THist → ℝ≥0∞} (a : P84R.TM d J G f) (i : PA.KT d) :
    Borel (fun ℓ => f (path d J G i ℓ)) := by
  intro n e
  simp only [path_lst]
  exact a _ _ e

theorem path_valid (hd : 0 < d) (h : P84A.Based d J G) (i : PA.KT d) (ℓ : List Ev) :
    ((∀ z, FHG.okT d ((pack ℓ).2.2 z)) ∧
      ∃ v, run (path d J G i ℓ).acts (FHG.perW i) = some v ∧
        ∀ x ∈ (FHG.tbox d 1).sites, v x = FHG.perW i x) ↔
      P84A.legal d ℓ ∧
        run (P84A.primary d (P84A.base G ℓ)) (FHG.perW i) = some (FHG.perW i) := by
  have a := P84A.rec_valid hd h i (pack ℓ).2.1 (pack ℓ).2.2
  rw [show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ] at a
  exact a

#print axioms unroll_inj
#print axioms pack_lst
#print axioms mass_finite
#print axioms path_borel
#print axioms path_valid
end P84T
