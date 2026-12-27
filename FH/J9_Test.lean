/- A finite union of good records as a test of the actual crossing
   moves and end words. The full move specifies the outer half. -/
import FH.J9_Cut
import FH.J8_Tilt
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}


def step (i o : Unit1) : Face → FreeEvent
  | .x1lo => .move o.x true o.a i.a o.a' i.a'
  | .x2lo => .move o.x false o.a i.a o.a' i.a'
  | .x1hi => .move i.x true i.a o.a i.a' o.a'
  | .x2hi => .move i.x false i.a o.a i.a' o.a'
  | _ => .pin i.x i.a i.a'

def events (d : CoreDatum) (i : Fin d.n) := step (d.inn i) (d.out i) (d.f i)

def Match (B : Box) (lam : Record) (d : CoreDatum) (T : Set (Fin d.n → ℝ))
    (L : List Ev) (u v : Word) : Prop :=
  ∃ ts ∈ T, L = lst ts (events d) ∧ recP B lam L u v = d.rcd ts

def pick (B : Box) (lam : Record) (F : Finset ℕ) (dat : ℕ → CoreDatum)
    (G : ∀ i, Set (Fin (dat i).n → ℝ)) (L : List Ev) (u v : Word) : ℝ≥0∞ :=
  FH.HX.Sh.ind (∃ i ∈ F, Match B lam (dat i) (G i) L u v)

lemma words {T : Set (Fin d.n → ℝ)} {L : List Ev} {w : Word × Word}
    (h : Match B lam d T L w.1 w.2) : w = (d.wlo,d.whi) := by
  obtain ⟨ts,_,_,e⟩ := h
  exact Prod.ext (congrArg Record.wlo e) (congrArg Record.whi e)

def table (S : State) (b : V3_D) (B : Box) (d : CoreDatum) (T : Set (Fin d.n → ℝ))
    (n : ℕ) (e : Fin n → FreeEvent) (ts : Fin n → ℝ) : ℝ≥0∞ :=
  if hn : n = d.n then
    if (hn ▸ e : Fin d.n → FreeEvent) = events d then
      T.indicator (fun t => Zfree S b .open_ B (d.rcd t)) (hn ▸ ts)
    else 0
  else 0

lemma table_at {T : Set (Fin d.n → ℝ)} {e : Fin n → FreeEvent} {ts : Fin n → ℝ}
    {u v : Word} (h : Match B lam d T (lst ts e) u v) (S : State) (b : V3_D) :
    table S b B d T n e ts = Zfree S b .open_ B (recP B lam (lst ts e) u v) := by
  obtain ⟨s,hs,he,hr⟩ := h
  have hn : n = d.n := by simpa [lst] using congrArg List.length he
  subst n
  have h' := List.ofFn_injective he
  have ht : ts = s := funext fun i => congrArg Prod.fst (congrFun h' i)
  have hv : e = events d := funext fun i => congrArg Prod.snd (congrFun h' i)
  rw [hr,ht,hv]
  simp [table,Set.indicator_of_mem hs]

lemma table_meas (h : FH.KQ.Sup S Φ) (b : V3_D) (B : Box)
    {T : Set (Fin d.n → ℝ)} (hm : MeasurableSet T) (n : ℕ) (e : Fin n → FreeEvent) :
    Measurable (fun ts => table S b B d T n e ts) := by
  by_cases hn : n = d.n
  · subst n
    by_cases he : e = events d
    · simpa [table,he] using (Z_meas h b B d).indicator hm
    · simp [table,he]
  · simp [table,hn]

end FH.J9
#print axioms FH.J9.table_at
