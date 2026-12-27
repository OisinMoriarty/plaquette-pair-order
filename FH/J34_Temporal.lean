import FH.J34_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J34
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)


lemma temporal (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (h : q ∈ slots k j) (o : Site)
    (f : (tile q).f.temporal = true) (p : 0 < H)
    (ice : J23.Ice S Q a b lam k cp H) :
    Proxy S b Q lam k s.hk cp o q
      (bound (coeff U H (tol S.P)) (Q.s^S.P.σ) a (radius Q.s k j)) := by
  let r := radius Q.s k j
  let E := pin Q k q
  obtain ⟨edge,sz⟩ := J23.setup s l h
  have rp : 0 < r := by unfold r; linarith
  have ru : r ≤ Q.s := J23.radius_le s.room.1.le _ _
  obtain ⟨u,v⟩ := J33.time_face (Q:=Q) (k:=k) f
  have fr := ice r o E u v (by unfold r; linarith) ru sz
    (fun i _ ht => J23.inner s l h o i ht)
  have cost := (J23.open_cost s l h o).mul (er (1/S.P.h₀^2)) ENNReal.ofReal_ne_top
  obtain ⟨Φ,hs⟩ := s.rep
  have both := cost.add fr hs (fun i t _ _ ev => measurable_const.mul
    (J22.price_meas S.P (coreBox (plot Q k cp o i t) k s.hk)
      (cell (plot Q k cp o i t) k q) (tile q) lam
      (fun x => er (hfun (x/r^2))) _ ev))
  refine ⟨fun i t ℓ =>
    let V := plot Q k cp o i t
    FH.HX.Sh.ind (Bad S.P S.P.h₀ (cell V k q)
      (J10.read (coreBox V k s.hk) lam ℓ) (tile q)),
    fun _ _ => J22.bad_meas _ _ _ _ _,?_,?_⟩
  · refine both.mono (fun i t _ => J11.hist_mono fun ℓ => ?_) (price s p rp ru)
    let V := plot Q k cp o i t
    have w : (tile q).width (cell V k q) = r := width h V
    have hi := indicator (J23.grid_contact s l h o i t) f
      (J23.rel Q k cp q o i t).symm s.ok.d1.h0pos (by linarith [s.ok.d1.h0le])
      (show 0 < (tile q).width (cell V k q) by rwa [w]) lam ℓ
    rw [w] at hi
    exact hi
  · intro i t _ ℓ _ _ V W _
    unfold tick
    split
    · next hit =>
      rw [ENNReal.ofReal_one]; exact (ind_t hit.1).symm.le
    · rw [ENNReal.ofReal_zero]; exact zero_le _

end FH.J34
#print axioms FH.J34.temporal
