/-
The ordinary action list of a glued history. Admission supplies distinct exterior
clock times. The new interior times are distinct and avoid them almost everywhere.
-/
import FH.Proof_Half
import FH.Proof_Joined
import FH.Proof_Net
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)


def raw (V : CbB d J) (e : ExB d J) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : List Timed :=
  (rcB V.1 e).timed ++ List.ofFn fun i =>
    ⟨liftClock V.1 J (ts (σ i)), (ev (σ i)).1.units, (ev (σ i)).1.isPin⟩

omit [NeZero J] in
theorem raw_mem {u : Timed} :
    u ∈ raw V e ev ts σ ↔ (∃ m ∈ (rcB V.1 e).acts, (⟨m.t,[m.u],false⟩ : Timed) = u) ∨
      ∃ i, (⟨liftClock V.1 J (ts i),(ev i).1.units,(ev i).1.isPin⟩ : Timed) = u := by
  simp only [raw,List.mem_append,Record.timed,List.mem_map,List.mem_ofFn]
  exact or_congr Iff.rfl ⟨fun ⟨i,h⟩ => ⟨σ i,h⟩,fun ⟨i,h⟩ => ⟨σ.symm i,by simpa using h⟩⟩

theorem unit_mem {ev : Ev0 Q} {u : Unit1} (hu : u ∈ ev.1.units) : u.x ∈ Q.sites := by
  rcases ev with ⟨A,h⟩
  cases A with
  | pin => obtain rfl := List.mem_singleton.mp hu; exact h.1
  | move =>
    simp [FreeEvent.units] at hu
    rcases hu with rfl|rfl
    · exact h.1
    · exact h.2.1

theorem raw_base (hr : Rok V.1 e) {u : Timed} (hu : u ∈ raw V e ev ts σ)
    {v : Unit1} (hv : v ∈ u.us) : v.x ∈ V.1.sites := by
  rcases raw_mem.mp hu with ⟨m,hm,rfl⟩|⟨i,rfl⟩
  · obtain rfl := List.mem_singleton.mp hv
    exact (wall_to_ext V hr hm).1
  · exact unit_mem (ev:=ev i) hv

omit [NeZero J] in
theorem raw_one (V : CbB d J) (e : ExB d J) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Site) : FH.R4.One (raw V e ev ts σ) x := by
  intro u hu
  rcases raw_mem.mp hu with ⟨m,hm,rfl⟩|⟨i,rfl⟩
  · exact (List.length_filter_le _ _).trans le_rfl
  · simpa only [List.map_id] using FH.R4.unit_one (width V).2.2 (ev i).1 id
      (fun u v h => congrArg (FHG.redT d) h) x

theorem wall_clock (h : adC P g V.1 e) :
    (rcB V.1 e).timed.Pairwise fun a b => a.t ≠ b.t := by
  have hnd : (rcB V.1 e).clock.Nodup := h.2.2.2.2.2.2.1.1.1
  unfold Record.clock List.Nodup at hnd
  rw [List.filter_eq_self.mpr (fun m hm => decide_eq_true
    (show m.kind ≠ .added by rw [rcB_half V.1 e m hm]; decide)),List.pairwise_map] at hnd
  exact List.pairwise_map.mpr hnd

theorem raw_ne (h : adC P g V.1 e) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) (σ : Equiv.Perm (Fin n)) :
    (raw V e ev ts σ).Pairwise fun a b => a.t ≠ b.t := by
  refine List.pairwise_append.mpr ⟨wall_clock (V:=V) h,?_,?_⟩
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    exact fun he => hij.ne (σ.injective (ht.1.2.injective
      (clock_inj V.1 (ht.1.1 (σ i)) (ht.1.1 (σ j)) he)))
  · intro u hu v hv
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    obtain ⟨A,hA,_,_,he⟩ := (wall_to_ext V h.1 hm).2
    obtain ⟨j,hj⟩ := mem_acs'.mp hA
    have hvA : A.1 ∈ Set.Ioo 0 (J:ℝ) := hj ▸ h.1.can.tm j
    exact fun q => hf (σ i) A hA (clock_inj V.1 (ht.1.1 (σ i)) hvA
      ((show m.t = liftClock V.1 J (ts (σ i)) from q).symm.trans he))

theorem raw_srt (h : adC P g V.1 e) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) (σ : Equiv.Perm (Fin n)) (x : Site) :
    Srt (TV (chron (raw V e ev ts σ)) x) :=
  FH.R4.srt_chron (raw_one V e ev ts σ x) ((raw_ne h ht hf ev σ).imp fun h' _ _ => h')

theorem raw_off (h : Rok V.1 e) (hx : x ∉ V.1.sites)
    (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    TV (chron (raw V e ev ts σ)) x = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
  obtain ⟨u,hu,v,hv,rfl,_⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
  exact hx (raw_base h hu hv)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.raw_srt
#print axioms FH.RiskH.Bridge.raw_off
