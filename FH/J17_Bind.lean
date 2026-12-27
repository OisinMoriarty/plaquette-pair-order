/- Retain even tied wall records in the open insertion estimate. -/
import FH.J17_Alx
import FH.KG_Shift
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

open FH.HX.Sh (fib fib_append)
variable {L : List Ev}

lemma bind_alx (hl : Unrestr Q lam) (he : ∀ i, Interior Q (ts i) (ev i))
    (p : (lst ts ev ++ L).Perm ℓ) (s : Srt ℓ) (x : Site) :
    alx x (chron (lam.timed ++ ℓ.map tmE)) =
      alx x (chron (presG Q lam (inserted ts ev 0) ++ L.map tmE)) := by
  have h := (alx_physical he x).append_right (alx x (L.map tmE))
  rw [← alx_append,← alx_append,← List.map_append] at h
  have q := h.trans (alx_perm x (p.map _))
  refine fibg_ext Prod.fst (alx_sorted (chron_so _) x) (alx_sorted (chron_so _) x) fun t => ?_
  rw [presG_eq hl he,List.append_assoc,alx_chron,alx_chron,fib_append,fib_append,
    alx_append,alx_append,fiber_unique q s t]

lemma same {l l' : List Timed} {w w' : Word}
    (s : So' Timed.t l) (s' : So' Timed.t l') (e : ∀ x, alx x l = alx x l')
    (ok : FHGR.U.PotOkM P.ε₀ Φ) (v : run l w = some w') (Q : Box) :
    run l' w = some w' ∧ occupation Q w l = occupation Q w l' ∧
      FHG.PhiOnM Φ Q .open_ [] ⟨w,l⟩ = FHG.PhiOnM Φ Q .open_ [] ⟨w,l'⟩ := by
  have v' : run l' w = some w' := (run_ch ..).mpr fun x => by
    rw [← e]; exact (run_ch ..).mp v x
  have a (R : Finset Site) : ∀ x ∈ R, alx x l = alx x l' := fun x _ => e x
  refine ⟨v',?_,?_⟩
  · unfold occupation; congr 1; funext t; unfold count
    rw [Finset.sum_congr rfl fun x hx => by
      rw [FH.KG.word_on s s' v v' (a Q.sites) (fun _ _ => rfl) hx t]]
  · unfold FHG.PhiOnM
    refine tsum_congr fun X => ?_
    have h := FH.KG.agree_on s s' v v' (a (X.image Prod.fst)) (fun _ _ => rfl)
      (X := X) (fun z hz => Finset.mem_image_of_mem Prod.fst hz)
    rw [ok.reads _ _ _ [] [] h rfl]

lemma bind (ok : FHGR.U.PotOkM P.ε₀ Φ) (hl : Unrestr Q lam)
    (he : ∀ i, Interior Q (ts i) (ev i)) (p : (lst ts ev ++ L).Perm ℓ) (s : Srt ℓ) :
    wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi lam.timed ℓ ≤
      er ((lst ts ev).map (ampL P 0 0)).prod *
      wL P 0 0 (FHG.PhiOnM Φ Q .open_ []) Q lam.wlo lam.whi
        (presG Q lam (inserted ts ev 0)) L := by
  unfold wL
  dsimp only
  split_ifs with h h'
  · obtain ⟨v,hv,_⟩ := h.2
    obtain ⟨-,a,b⟩ := same (chron_so _) (chron_so _) (bind_alx hl he p s) ok hv Q
    rw [a,b,← (p.map _).prod_eq,List.map_append,List.prod_append,mul_assoc,
      ENNReal.ofReal_mul (amp_prod_nn _ _)]
  · obtain ⟨ho,v,hv,hr⟩ := h
    exact False.elim (h' ⟨fun y hy => ho _ (p.mem_iff.mp (List.mem_append_right _ hy)),
      v,(same (chron_so _) (chron_so _) (bind_alx hl he p s) ok hv Q).1,hr⟩)
  all_goals exact zero_le _

end FH.J17
#print axioms FH.J17.bind
