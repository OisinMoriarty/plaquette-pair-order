/-
FH.Ins_Bind. Removing distinguished ordinary moves preserves the other amplitudes, including all pin activities and the field.
-/
import FH.Ins_Cost
import FH.HX_WY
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

theorem prod_nn (hg : 0 ≤ g) (M : List Ev) : 0 ≤ (M.map (ampL P g b)).prod := by
  induction M with
  | nil => simp
  | cons y l ih => exact mul_nonneg (ampL_nn hg y) ih

theorem prod_le (P : Params) (hg : 0 ≤ g) (h1 : g ≤ 1) (hb : n3 b ≤ 1)
    (h : ∀ y ∈ lst ts ev, y.2.ok Q.sites) :
    er ((lst ts ev).map (ampL P g b)).prod ≤ er ((2*P.τ)^n) := by
  rw [prodL hg, ENNReal.ofReal_pow (by have := P.hτ; positivity)]
  simpa using (Finset.prod_le_prod' (s:=Finset.univ)
    (f:=fun i => er (ampL P g b (ts i,ev i))) (g:= fun _ => er (2*P.τ))
    (fun i _ => ENNReal.ofReal_le_ofReal (ampL_le hg h1 hb (h (ts i,ev i) (List.mem_ofFn.2 ⟨i,rfl⟩)))))

def mass (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : MPot) (e : ExtM)
    (Q : Box) (lam : Record) (G : Graph) (ℓ : List Ev) : ℝ≥0∞ :=
  wL P g b (PhiOnM Φ Q e G.marks) Q lam.wlo lam.whi (presG Q lam G) ℓ

theorem bind (hg : 0 ≤ g) (h1 : g ≤ 1) (hb : n3 b ≤ 1) (pf : U.PotOkM P.ε₀ Φ)
    (he : ∀ i, Interior Q (ts i) (ev i)) (p : (lst ts ev ++ M).Perm ℓ) (s : Srt ℓ) :
    mass P g b Φ ext Q lam G ℓ ≤ er ((2*P.τ)^n) * BP.E (20*n) *
      mass P g b Φ ext Q lam (join G (inserted ts ev Λ)) M := by
  have tr := trace G lam Λ he p s
  unfold mass wL
  dsimp only
  split_ifs with h h'
  · have hi : ∀ y ∈ lst ts ev, y.2.ok Q.sites :=
      fun y hy => h.1 _ (p.mem_iff.mp (List.mem_append_left _ hy))
    have q := phi_ins pf Q ext G ts ev Λ lam.wlo tr
    rw [same_occ tr,← (p.map _).prod_eq,List.map_append,List.prod_append,
      ENNReal.ofReal_mul (mul_nonneg (prod_nn hg _) (prod_nn hg _)),
      ENNReal.ofReal_mul (prod_nn hg _),ENNReal.ofReal_mul (prod_nn hg _)]
    rw [mul_assoc, mul_assoc _ (BP.E _), mul_left_comm (BP.E _)]
    refine mul_le_mul' (prod_le P hg h1 hb hi) (mul_le_mul' le_rfl ?_)
    change BP.E _ ≤ BP.E _ * BP.E _
    rw [← BP.E_add]
    exact BP.E_le (by linarith only [q])
  · obtain ⟨ho,v,hv,hr⟩ := h
    rw [same_run tr] at hv
    exact False.elim (h' ⟨fun y hy => ho _ (p.mem_iff.mp (List.mem_append_right _ hy)),v,hv,hr⟩)
  all_goals exact zero_le _
#print axioms bind
end FH.Ins
