/-
Site-by-site equivalence between the conditioned torus and the ordinary run.
This uses the realized lower face only after the post-seam part has established
the upper face. No assumption of positivity or global consistency of the exterior.
-/
import FH.Proof_Boundary
import FH.Proof_Hit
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

open FH.R6.CN (Realized)

def matchesAt (Q : Box) (e : ExB d J) (ω : Hs d) (z : Pl d) : Prop :=
  vl ω z (md J Q.t0) = e.1 z ∧ Checked ω z (inT Q J) ∧
  vm ω z (mdR J Q.t1) = e.2.1 z ∧ (inT Q J 0 → vl ω z J = ω.1.2.1 z)

omit [NeZero J] in
theorem kin_checked {ω : Hs d} (h : Kin Q J e.1 e.2.1 ω) {z : Pl d} (hz : inS Q z) :
    Checked ω z (inT Q J) := by
  intro i hi ha
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp ha
  rw [h.1 i z p hp ⟨hz,hi⟩,inL,hp]
  rfl

omit [NeZero J] in
theorem kin_match {ω : Hs d} :
    Kin Q J e.1 e.2.1 ω ↔ ∀ x ∈ Q.sites, matchesAt Q e ω (tp d x) := by
  constructor
  · intro h x hx
    have hz := plain_in (d:=d) hx
    exact ⟨(h.2.1 _ hz).1,kin_checked h hz,(h.2.1 _ hz).2,fun hs => h.2.2 _ ⟨hz,hs⟩⟩
  · intro h
    have hall : ∀ z, inS Q z → matchesAt Q e ω z := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := (inS_iff Q z).mp hz
      exact h x hx
    refine ⟨fun i z p hp hz => ?_,fun z hz =>
      ⟨(hall z hz).1,(hall z hz).2.2.1⟩,fun z hz => (hall z hz.1).2.2.2 hz.2⟩
    have ha : FH.R6.At ω z i := by rw [FH.R6.At,hp]; rfl
    rw [(hall z hz.1).2.1 i hz.2 ha,inL,hp]
    rfl

open Classical in
def representative (Q : Box) (z : Pl d) :=
  if h : inS Q z then ((inS_iff Q z).mp h).choose else (0,0)

theorem rep_mem {z : Pl d} (hz : inS Q z) :
    representative Q z ∈ Q.sites ∧ tp d (representative Q z) = z := by
  rw [representative,dif_pos hz]
  exact ((inS_iff Q z).mp hz).choose_spec

omit [NeZero J] in
theorem rep_tp (hx : x ∈ V.1.sites) : representative V.1 (tp d x) = x := by
  have h := rep_mem (d:=d) (plain_in hx)
  exact tp_injOn V.1 (width V).1.le (width V).2.1.le h.1 hx h.2

open Classical in
def needed (V : CbB d J) (e : ExB d J) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : SeamW V.1 J d :=
  ⟨fun z => if seam V.1 J z then
      seed V.1 J (TV (chron (raw V e ev ts σ)) (representative V.1 z)) (e.1 z)
    else .e, fun _ h => if_neg h⟩

omit [NeZero J] in
theorem needed_iff :
    w = needed V e ev ts σ ↔ ∀ x ∈ V.1.sites, inT V.1 J 0 →
      w.1 (tp d x) = seed V.1 J (TV (chron (raw V e ev ts σ)) x) (e.1 (tp d x)) := by
  classical
  constructor
  · rintro rfl x hx hs
    simp only [needed,if_pos (show seam V.1 J (tp d x) from ⟨plain_in hx,hs⟩),rep_tp hx]
  · intro h
    apply Subtype.ext
    funext z
    by_cases hz : seam V.1 J z
    · obtain ⟨x,hx,rfl⟩ := (inS_iff V.1 z).mp hz.1
      simp only [needed,if_pos hz,rep_tp hx]
      exact h x hx hz.2
    · exact (w.2 z hz).trans ((needed V e ev ts σ).2 z hz).symm

def valid (Q : Box) (l : Record) (L : List Timed) :=
  ∃ v, run L l.wlo = some v ∧ ∀ x ∈ Q.sites, v x = l.whi x

omit [NeZero J] in
theorem lo (e : ExB d J) (hx : x ∈ Q.sites) : (rcB Q e).wlo x = e.1 (tp d x) := by
  classical
  exact if_pos hx
omit [NeZero J] in
theorem hi (e : ExB d J) (hx : x ∈ Q.sites) : (rcB Q e).whi x = e.2.1 (tp d x) := by
  classical
  exact if_pos hx

theorem valid_iff (h : Rok V.1 e) (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) :
    valid V.1 (rcB V.1 e) (chron (raw V e ev ts σ)) ↔
    ∀ x ∈ V.1.sites, chain (TV (chron (raw V e ev ts σ)) x) (e.1 (tp d x)) =
      some (e.2.1 (tp d x)) := by
  classical
  constructor
  · rintro ⟨v,hr,he⟩ x hx
    rw [← lo e hx,← hi e hx,← he x hx]
    exact (FH.R4.run_iff _ _ _).mp hr x
  · intro hh
    refine ⟨(rcB V.1 e).whi,(FH.R4.run_iff _ _ _).mpr (fun x => ?_),fun _ _ => rfl⟩
    by_cases hx : x ∈ V.1.sites
    · rw [lo e hx,hi e hx]
      exact hh x hx
    · rw [raw_off h hx]
      simp [rcB,recT,hx,chain]

theorem site_match (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hx : x ∈ V.1.sites)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (σ : Equiv.Perm (Fin n)) :
    matchesAt V.1 e (joined V e ev w ts) (tp d x) ↔
    chain (TV (chron (raw V e ev ts σ)) x) (e.1 (tp d x)) = some (e.2.1 (tp d x)) ∧
    (inT V.1 J 0 → w.1 (tp d x) = seed V.1 J (TV (chron (raw V e ev ts σ)) x) (e.1 (tp d x))) := by
  have hc := joined_can h.1 ht hf ev w
  have hp := site_period h ht hf hx ev w σ
  have hz := plain_in (d:=d) hx
  have hse : ∀ hs : inT V.1 J 0, (joined V e ev w ts).1.2.1 (tp d x) = w.1 (tp d x) :=
    fun hs => joined_seam V e ev w ts ⟨hz,hs⟩
  constructor
  · rintro ⟨ha,ha'⟩
    have hu := (one_site hc hp (cb_len V) ha _).mpr ha'
    exact ⟨hu.1,fun hs => (hse hs).symm.trans (hu.2 hs)⟩
  · rintro ⟨hchain,hseed⟩
    have hs' := fun hs => (hse hs).trans (hseed hs)
    have ha := lower_from_read hr ht hc hz (fun hs =>
      ((second_run hc hp (cb_len V) hs _).mp
        ((chain_cut hp.sort _ _ _ _).mp ⟨hchain,hs' hs⟩).2).2)
    exact ⟨ha,(one_site hc hp (cb_len V) ha _).mp ⟨hchain,hs'⟩⟩

theorem glued_iff (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d) (σ : Equiv.Perm (Fin n)) :
    Kin V.1 J e.1 e.2.1 (joined V e ev w ts) ↔
      valid V.1 (rcB V.1 e) (chron (raw V e ev ts σ)) ∧ w = needed V e ev ts σ := by
  rw [kin_match,valid_iff h.1,needed_iff]
  constructor
  · exact fun hs =>
      ⟨fun x hx => ((site_match h hr ht hf hx ev w σ).mp (hs x hx)).1,
       fun x hx => ((site_match h hr ht hf hx ev w σ).mp (hs x hx)).2⟩
  · exact fun ⟨h₁,h₂⟩ x hx => (site_match h hr ht hf hx ev w σ).mpr ⟨h₁ x hx,h₂ x hx⟩

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.site_match
#print axioms FH.RiskH.Bridge.glued_iff
