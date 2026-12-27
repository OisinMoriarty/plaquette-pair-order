import FH.H22_Cap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def fixed (t : ℝ) : Energy := fun _ _ => t

theorem boundary_unit (P : Params) (Q : Box) (lam : Record) :
    actualWall P Q lam (fixed 1) = (netCount Q lam : ℝ) := by
  have e : pulse (fixed 1) = fun a => (a.u.dn:ℝ) := by ext; simp [pulse,fixed]
  simp only [actualWall,B.bdry,e,fixed,mul_one,netCount,FH.count,sumDn,
    Int.cast_sub,Int.cast_sum,Int.cast_list_sum,List.map_map,Function.comp_def]
  rw [←Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem fixed_free (t s : ℝ) (e : FreeEvent) :
    (if e.isPin then 0 else B.evWork (fixed s) t e) = 0 := by
  cases e <;> simp [B.evWork,FreeEvent.isPin,fixed]

theorem fixed_work (c : Case) (w : Wit) (fl : FreeList) :
    work c w fl (fixed 1) (fixed 0) = 0 := by
  simp only [work,B.Xpath,fixed_free,Finset.sum_const_zero,zero_add]
  simp [fixed,aggregate,wire,valueAt]

theorem Genuine.net (h : Genuine rk c w fl) : pins w fl (fixed 1) = (w.m:ℝ) := by
  have e := h.bill (φ:=fixed 1) (M:=0) (fun _ _ => by simp [fixed,valueAt])
  rw [mul_zero,abs_nonpos_iff,sub_eq_zero,boundary_unit] at e
  have a : B.ACOn w.Q (fixed 1) (fixed 0) := fun _ _ =>
    ⟨intervalIntegrable_const,fun _ _ => by simp [fixed]⟩
  rw [h.identity a,fixed_work,zero_add] at e
  exact e.symm

#print axioms Genuine.net
end FH.H22
