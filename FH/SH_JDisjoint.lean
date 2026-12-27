/-
  Optimize the dyadic cut and charge disjoint rectangular tests to the initial volume and the individual field faces.
-/
import FH.SH_JRefine
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

def border (P₀ : Params) (Cp : ℝ) := toll P₀ + Cp

def interfaces (P₀ : Params) (c : DConst) (Cp : ℝ) := cuts P₀ c Cp * collar P₀.σ

theorem Env.disjoint (h : Env P₀ c S Φ D Cp rk) (ht : Test F)
    (t : Boxes ι) (hfit : t.Fits S.P F) (hw : (mesh 0:ℝ) ≤ w) (hd : w ≤ D)
    (hq : Large Q w) : Raised rk S Φ D Cp F Q
      (t.price S.P (2*Cp) (2 * border P₀ Cp) (interfaces P₀ c Cp) w Q) := by
  obtain ⟨n,hn,hl⟩ := mesh_chosen hw
  have hp := zero_lt_one.trans_le (mesh_one n)
  have hV : Large Q (mesh n) := ⟨hn.trans hq.1,hn.trans hq.2.1,hn.trans hq.2.2⟩
  have hc := cuts_nn P₀ c h.nn
  have hs := h.ok.exp.σpos
  let f := t.profile S.P.σ hfit
  have hr := h.cut ht f hc hV (h.blocks ht f n (hn.trans hd))
  refine (hr.mono (f.initial hs.le Q n)).mono ?_
  have h1 := twice hp hn hl hs.le
  have h2 := mul_le_mul_of_nonneg_right h1 (volume_nn Q)
  have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg (toll_nn S.P) h.nn)
  have h4 := mul_le_mul_of_nonneg_left (t.total_le hfit hs Q hn) hc
  have h5 := mul_le_mul_of_nonneg_left (t.energy_le Q) h.nn
  unfold Profile.expense scale Boxes.price border interfaces
  rw [wt (hp.trans_le hn),← h.charge,← h.ok.same.σ]
  change S.P.p * Q.vol + Cp * t.energy Q + _ + cuts P₀ c Cp * (t.profile S.P.σ hfit).total n Q ≤ _
  linarith only [h3,h4,h5]

theorem Env.test (h : Env P₀ c S Φ D Cp rk) (t : Boxes ι) :
    Test (currentField S.P Graph.empty t.val) := by
  have hν : 2 + |S.P.ν| ≤ 4 := by
    have h₁ := abs_add_le (S.P.ν-1) 1
    rw [sub_add_cancel,abs_one] at h₁
    linarith [h.ok.d1.nu]
  exact ⟨t.val_unit.addVert _ _,t.val_unit.isMeas _ _,t.val_unit.ceiling _ _ hν,
    fun _ _ he => t.val_unit.mv he⟩

theorem Env.weigh (h : Env P₀ c S Φ D Cp rk) (t : Boxes ι)
    (hw : (mesh 0:ℝ) ≤ w) (hd : w ≤ D) (hq : Large Q w) (hl : Unrestricted 16 Q lam) :
    Tr.weigh Q (density S t.b Q lam)
      (fun fl => er (Real.exp (t.reads S.P ((watch S.P Q lam).hist fl)))) ≤
    er (Real.exp (t.price S.P (2*Cp) (2 * border P₀ Cp) (interfaces P₀ c Cp) w Q +
      Cp * aR S.P D ^ 2 * Q.vol)) := by
  have hp : plain (tidy lam) := fun a ha => (tidy_wall hl a ha).1
  have hu := h.disjoint (h.test t) t (t.fits _ _) hw hd hq _ (tidy_wall hl)
  have hu' := (t.mass_eq rk (trial S Φ D) .open_ Q hp Graph.empty []).symm.trans_le hu
  have hu'' := (trial_free h.rep D rk t.b Q hp
    (fun fl => er (Real.exp (t.reads S.P ((watch S.P Q lam).hist fl))))).symm.trans_le hu'
  have he : density S t.b Q (tidy lam) = density S t.b Q lam := by
    funext fl
    simp only [density,tidy,Record.timed,List.map_map]
    rfl
  rwa [he] at hu''

#print axioms Env.disjoint
#print axioms Env.weigh
end FH.QG.SH.Avg
