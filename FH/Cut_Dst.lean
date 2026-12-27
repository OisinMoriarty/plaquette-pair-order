/-
Sort at a site after reserving all actual matrix units. Simultaneous distinct-site
units are retained. Canonical torus disjointness excludes any same-site tie.
-/
import FH.Cut_Acts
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

def touches (x : Site) (u : Timed) := ∃ v ∈ u.us, v.x = x
def hits (x : Site) (A : ℝ × Ac d) := ∃ a b, (tp d x,a,b) ∈ uo A.2

def separate (x : Site) (u v : Timed) := touches x u → touches x v → u.t ≠ v.t
def apart (Q : Box) (J : ℕ) (x : Site) (A B : ℝ × Ac d) :=
  hits x A → hits x B → liftClock Q J A.1 ≠ liftClock Q J B.1

theorem sep_symm (x : Site) {u v : Timed} (h : separate x u v) : separate x v u :=
  fun hv hu => (h hu hv).symm

omit [NeZero J] in
theorem apart_symm (Q : Box) (J : ℕ) (x : Site) {A B : ℝ × Ac d} (h : apart Q J x A B) :
    apart Q J x B A := fun hv hu => (h hu hv).symm

theorem apart_acs (Q : Box) {ω : Hs d} (hc : Can J ω) (x : Site) :
    (acs ω).Pairwise (apart Q J x) := by
  apply List.pairwise_ofFn.mpr
  rintro i j hij ⟨a,b,ha⟩ ⟨c',d',hb⟩ he
  exact hc.dj i j hij.ne (clock_inj Q (hc.tm i) (hc.tm j) he)
    _ ha _ hb rfl

theorem hit_unit (hG : Interior Q G) {A : ℝ × Ac d} (hA : A ∈ unB G)
    (h : touches x (unitOf Q J A)) : hits x A := by
  obtain ⟨v,hv,rfl⟩ := h
  exact ⟨_,_,(unit_data hG hA hv).2⟩

theorem rawM_dst (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (σ : Equiv.Perm (Fin n)) (x : Site) :
    FH.R4.Dst (rawM V e U ev ts σ) x := by
  have hp := ((filled_perm V G e ev w ts).pairwise_iff (apart_symm V.1 J x)).mp
    (apart_acs V.1 hc x)
  obtain ⟨_,hp,hm⟩ := List.pairwise_append.mp hp
  change List.Pairwise (separate x) _
  rw [(rawM_perm V e U ev ts σ).pairwise_iff (sep_symm x)]
  refine List.pairwise_append.mpr ⟨(raw_ne h ht hf ev σ).imp fun h' _ _ => h',?_,?_⟩
  · rw [List.Perm.pairwise_iff (sep_symm x) hU,List.pairwise_map]
    exact hp.imp_of_mem fun ha hb he hu hv =>
      he (hit_unit hG ha hu) (hit_unit hG hb hv)
  · rintro u hu v hv ⟨q,hq,rfl⟩ htv
    obtain ⟨A,hA,_,huA,he⟩ := inside_unit h.1 ht w hu hq
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp (List.Perm.mem_iff hU |>.mp hv)
    rw [he]
    exact hm A (List.mem_append.mpr (joined_mem.mp hA)) B hB ⟨_,_,huA⟩ (hit_unit hG hB htv)

theorem rawM_srt (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (σ : Equiv.Perm (Fin n)) (x : Site) :
    Srt (TV (chron (rawM V e U ev ts σ)) x) :=
  FH.R4.srt_chron (rawM_one hU e ev ts σ x) (rawM_dst h hG hU ht hf hc σ x)

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.rawM_srt

