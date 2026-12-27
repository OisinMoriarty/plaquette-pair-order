/- Integrate the undisplayed moves using the marked prior. -/
import FH.J17_Bind
import FH.J17_Shuffle
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms J_mul J_le up_eq up_meas)

def openW (P : Params) (m : ℕ) (Φ : MPot) (lam : Record) (pres : List Timed) :=
  Wk P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m)
    lam.wlo lam.whi pres

lemma open_mm (h : FHGR.U.PotOkM P.ε₀ Φ) (m : ℕ) (lam : Record) (pres : List Timed) :
    MM (FH.HX.Sh.up (openW P m Φ lam pres)) :=
  up_meas _ fun _ ev => FH.P.weight_meas h.toPotOkM P 0 0 (FHG.tbox m m) .open_ _ _ _ ev

lemma box_sx (hm : 0 < m) (n : ℕ) : simplex (FHG.tbox m m) n = Sx 0 m n := by
  unfold simplex Sx
  rw [show (FHG.tbox m m).t1 = m by simp [FHG.tbox,Box.t1,hm]]
  rfl

lemma open_J (P : Params) (hm : 0 < m) (Φ : MPot) (lam : Record) (pres : List Timed) :
    J 0 m (FH.HX.Sh.up (openW P m Φ lam pres)) =
    kernel P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m)
      lam.wlo lam.whi pres := by
  rw [J_up,kernel]
  simp only [box_sx hm]
  rfl

def cost (P : Params) (m : ℕ) (U : ℝ) := P.p * (m:ℝ)^3 + U * (m:ℝ)^(2+P.σ)

lemma complement (pf : FHGR.U.PotOkM P.ε₀ Φ) (hm : 0 < m)
    (k : KBound P m Φ U) (hl : Unrestr (FHG.tbox m m) lam)
    (hs : ts ∈ Sx 0 m n) (he : ∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) :
    J 0 m (fun M => FH.HX.Sh.up (openW P m Φ lam lam.timed) (ms ts ev + M)) ≤
      er (Real.exp (cost P m U)) * er ((rate P m)^n) := by
  let pres := presG (FHG.tbox m m) lam (inserted ts ev 0)
  let H := FH.HX.Sh.up (openW P m Φ lam pres)
  refine le_trans (b := J 0 m fun M => er ((P.τ/2)^n) * H M) ?_ ?_
  · refine J_le (Set.finite_range ts).countable fun N t g ht hS => ?_
    obtain ⟨N',t',g',ht',eM,r⟩ := merge_srt (f := ev) (ev := g) hs ht hS
    dsimp only [H]
    rw [← eM,up_eq _ _ ht'.1,up_eq _ _ ht.1]
    have i : ∀ y ∈ lst ts ev, FH.DT.Mv m y.2 := lst_forall.mpr fun j => by
      obtain ⟨_,_,x,o,a,b,a',b',e,hx,_,h⟩ := he j
      exact ⟨x,o,a,b,a',b',e,hx,h⟩
    have q := bind pf hl he r (srt_ofFn _ ht'.1)
    rw [amp_prod i,lst,List.length_ofFn] at q
    rw [openW,Wk,weight_wL]
    exact q.trans_eq (congrArg (fun z => er ((P.τ/2)^n) * z) (weight_wL ..).symm)
  · unfold H
    rw [J_mul (open_mm pf m lam pres),open_J _ hm]
    refine (mul_le_mul_of_nonneg_left (k hl hs.1 he) (zero_le (er ((P.τ/2)^n)))).trans_eq ?_
    have := P.hτ
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      Real.exp_add _ (load m * n),mul_comm (load m), Real.exp_nat_mul, rate,mul_pow,cost]
    congr 1
    ring

end FH.J17
#print axioms FH.J17.complement
