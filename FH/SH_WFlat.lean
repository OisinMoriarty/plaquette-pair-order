/-
  A tilt that agrees inside one box with a fixed field has exactly the constant-field mass, even when only its restriction is constant.
-/
import FH.SH_PPressure
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}

structure Flat (P : Params) (F : Tilt G) (Q : Box) (b : Fin 3 → ℝ) : Prop where
  mv : ∀ y : Ev, Q.t0 < y.1 → y.1 < Q.t1 → y.2.ok Q.sites → F.mv y = mvE b y.2
  edge : ∀ e, Full Q G e → F.edge e = displacement G b e
  vert : ∀ u l, F.vert Q u l = b 2 * (occupation Q u l - P.ν * Q.vol)

theorem Flat.net_eq {P : Params} (h : Flat P F Q b) :
    net Q G F.edge = net Q G (fixed P G b).edge := by
  classical
  unfold net
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs with hh
  · rw [h.edge e hh];rfl
  · rfl

theorem Flat.safe (h : Flat c.P F Q b) (hg : Safe c G F Q s) :
    Safe c G (fixed c.P G b) Q s := by
  refine ⟨hg.graph,fun e he => ?_,hg.price,fun y hl hu he => ?_⟩
  · exact (h.edge e he).symm.trans_le (hg.edge e he)
  · exact (h.mv y hl hu he).symm.trans_le (hg.mv y hl hu he)

theorem Flat.density (h : Flat c.P F Q b) (rk : RankRule) (E : ExtM) (lam : Record)
    (Fl : List Flag) {ℓ : List Ev} (ht : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) :
    cash rk c E Q lam G Fl F ℓ = cash rk c E Q lam G Fl (fixed c.P G b) ℓ := by
  classical
  unfold cash
  split_ifs with hh
  · have hm : ℓ.map (rate c F) = ℓ.map (rate c (fixed c.P G b)) := by
      refine List.map_congr_left fun y hy => ?_
      unfold rate
      rw [h.mv y (ht y hy).1 (ht y hy).2 (hh.1 y hy)]
      rfl
    rw [hm]
    unfold energy
    rw [h.net_eq,h.vert];rfl
  · rfl

theorem Flat.eq (h : Flat c.P F Q b) (rk : RankRule) (E : ExtM) (lam : Record) (Fl : List Flag) :
    mass Q (cash rk c E Q lam G Fl F) =
      mass Q (cash rk c E Q lam G Fl (fixed c.P G b)) := by
  rw [mass_eq,mass_eq]
  refine tsum_congr fun n => tsum_congr fun e =>
    setLIntegral_congr_fun (Sx_meas Q.t0 Q.t1 n) fun ts ht => ?_
  refine h.density rk E lam Fl fun y hy => ?_
  rw [lst,List.mem_ofFn'] at hy
  obtain ⟨i,rfl⟩ := hy
  exact ht.2 i

theorem Flat.bound (h : Flat c.P F Q b) {x : ℝ} (hh : Bound rk c G (fixed c.P G b) Q s x) :
    Bound rk c G F Q s x := by
  intro hg Fl hf lam E hw he
  rw [h.eq rk E lam Fl]
  exact hh (h.safe hg) Fl hf lam E hw he

#print axioms Flat.bound
end FH.QG.SH.MF
