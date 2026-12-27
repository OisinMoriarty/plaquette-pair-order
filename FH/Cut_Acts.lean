/-
Actions prescribed by actual torus matrix units. Their order may be changed freely
before the final chronological sort, even where different sites act simultaneously.
-/
import FH.Cut_Torus
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

variable {U : List Timed}

def isSource : Ac d → Bool | .inl _ => false | .inr p => p.2.1.getD 0 != 0

def unitOf (Q : Box) (J : ℕ) (a : ℝ × Ac d) : Timed :=
  ⟨liftClock Q J a.1, (uo a.2).map fun v => ⟨representative Q v.1,v.2.1,v.2.2⟩, isSource a.2⟩

def Units (Q : Box) (G : Finset (MkB d J)) (U : List Timed) : Prop :=
  U.Perm ((unB G).map (unitOf Q J))

def rawM (V : CbB d J) (e : ExB d J) (U : List Timed) (ev : Fin n → Ev0 V.1)
    (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) : List Timed :=
  ((rcB V.1 e).timed ++ U) ++ List.ofFn fun i =>
    ⟨liftClock V.1 J (ts (σ i)), (ev (σ i)).1.units, (ev (σ i)).1.isPin⟩

omit [NeZero J] in
theorem rawM_perm (V : CbB d J) (e : ExB d J) (U : List Timed) (ev : Fin n → Ev0 V.1)
    (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    (rawM V e U ev ts σ).Perm (raw V e ev ts σ ++ U) := by
  unfold rawM raw
  rw [List.append_assoc,List.append_assoc]
  exact List.Perm.append_left _ List.perm_append_comm

omit [NeZero J] in
theorem rawM_mem {u : Timed} :
    u ∈ rawM V e U ev ts σ ↔ u ∈ raw V e ev ts σ ∨ u ∈ U := by
  rw [(rawM_perm V e U ev ts σ).mem_iff,List.mem_append]

theorem unit_data (hG : Interior Q G) {A : ℝ × Ac d} (hA : A ∈ unB G)
    {v : Unit1} (hv : v ∈ (unitOf Q J A).us) :
    v.x ∈ Q.sites ∧ (tp d v.x,v.a,v.a') ∈ uo A.2 := by
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
  obtain ⟨h1,h2⟩ := rep_mem ((marks_in hG hA).2 a ha)
  exact ⟨h1, by simp only [h2]; exact ha⟩

theorem rawM_base (hr : Rok V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    {u : Timed} (hu : u ∈ rawM V e U ev ts σ) {v : Unit1} (hv : v ∈ u.us) :
    v.x ∈ V.1.sites := by
  rcases rawM_mem.mp hu with h|h
  · exact raw_base hr h hv
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff hU |>.mp h)
    exact (unit_data hG ha hv).1

theorem rawM_one (hU : Units V.1 G U) (e : ExB d J) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) (x : Site) : FH.R4.One (rawM V e U ev ts σ) x := by
  intro u hu
  rcases rawM_mem.mp hu with h|h
  · exact raw_one V e ev ts σ x u h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff hU |>.mp h)
    obtain ⟨z,_,he⟩ := mem_unB.mp ha
    cases z with
    | ed | ps => contradiction
    | un x t a' b s =>
      obtain rfl := Option.some.inj he
      exact (List.length_filter_le _ _).trans le_rfl

theorem rawM_off (h : Rok V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (hx : x ∉ V.1.sites) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    TV (chron (rawM V e U ev ts σ)) x = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
  obtain ⟨u,hu,v,hv,rfl,_⟩ := FH.R4.mem_TV.mp (FH.R4.mem_TV_chron.mp hq)
  exact hx (rawM_base h hG hU hu hv)

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.rawM_off

