/-
FH.Ins_Sort. A sorted merge for an arbitrary box, with no assumptions on the labels.
-/
import FH.Ins_Bind
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

variable {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtM}

open FH.HX.Sh (ms up_eq up_meas MM J J_mul J_le Sx ms_list ms_nodup)
variable {c : Case} {w : Wit}

theorem sort_joint {s : Fin k → ℝ} {f : Fin k → FreeEvent}
    (hs : StrictMono s) (ht : StrictMono ts) (hS : ∀ i, ts i ∉ Set.range s) :
    ∃ (N : ℕ) (u : Fin N → ℝ) (e : Fin N → FreeEvent), StrictMono u ∧
      ms u e = ms s f + ms ts ev ∧ (lst s f ++ lst ts ev).Perm (lst u e) := by
  have nd : ((ms s f + ms ts ev).map Prod.fst).Nodup := by
    rw [Multiset.map_add]
    have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ),
        r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
      unfold ms at hr; rw [Multiset.map_map] at hr
      obtain ⟨i, -, h⟩ := Multiset.mem_map.1 hr; exact ⟨i, h⟩
    refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.injective,ms_nodup.2 ht.injective,
      Multiset.disjoint_left.2 fun {r} h3 h4 => ?_⟩
    obtain ⟨i, rfl⟩ := me _ _ _ h3; obtain ⟨j, hj⟩ := me _ _ _ h4
    exact hS j ⟨i,hj.symm⟩
  obtain ⟨N,u,e,mo,h⟩ := srt_ex nd
  refine ⟨N,u,e,mo,h,?_⟩
  rw [← Multiset.coe_eq_coe,← Multiset.coe_add,← ms_list,← ms_list,← ms_list,h]

def base (c : Case) (w : Wit) (G : Graph) :=
  Wk c.P c.g w.b (PhiOnM c.Φ w.Q w.ext G.marks) w.Q w.wall.wlo w.wall.whi (presG w.Q w.wall G)

theorem mm (hm : U.MeasOk rk) (pf : U.PotOkM c.P.ε₀ c.Φ) (w : Wit) (G : Graph) :
    MM (FH.HX.Sh.up (base c w G)) :=
  up_meas _ (hm.wt c {w with G := G} pf)

theorem pulled (c : Case) (w : Wit) (G : Graph) (ts : Fin n → ℝ)
    (ev : Fin n → FreeEvent) (ht : StrictMono ts) :
    FH.HX.Sh.up (base c w G) (ms ts ev) = mass c.P c.g w.b c.Φ w.ext w.Q w.wall G (lst ts ev) := by
  rw [up_eq _ _ ht,base,Wk,weight_wL]
  rfl
#print axioms pulled
#print axioms mm
end FH.Ins
