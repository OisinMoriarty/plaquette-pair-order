/-
Identification of the event time is made in the lifted interval, even
when the candidate and the parent straddle different copies of the seam.
-/
import FH.Trials_Nest
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

variable {t : ℝ}

theorem Nest.lifted (hn : Nest V.1 Q) (ht : t ∈ Set.Ioo 0 (J:ℝ)) (hh : inT Q J t) :
    locClock Q J t = liftClock V.1 J t := by
  obtain ⟨ha,_,hb⟩ := hn.ends
  obtain ⟨hi,hl⟩ := loc_mem hh
  obtain ⟨i,he⟩ := clock_mod (J:=J) V.1 t
  obtain ⟨h₁,h₂⟩ := clock_bounds V.1 ht
  have hp : V.1.t1 < V.1.t0 + J := add_lt_add_left (cb_len V) _
  refine period_unique (J:=J) (i:=-round ((t - (Q.t0 + Q.len/2)) / J)) ?_ he ?_ ?_
  · unfold locClock cdf; push_cast; ring
  all_goals linarith

theorem Nest.arc (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (ht : t ∈ Set.Ioo 0 (J:ℝ)) :
    inT (shift z j Q) J t ↔ Q.t0 < liftClock V.1 J t ∧ liftClock V.1 J t < Q.t1 := by
  rw [hp.arc]
  constructor
  · intro hh
    rw [← hn.lifted ht hh]
    exact loc_mem hh
  · obtain ⟨i,he⟩ := clock_mod (J:=J) V.1 t
    rw [inT_ex, he]
    exact fun h => ⟨i,h⟩

theorem Nest.time (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (ht : t ∈ Set.Ioo 0 (J:ℝ)) (hi : inT (shift z j Q) J t) :
    locClock (shift z j Q) J t = liftClock V.1 J t + j := by
  obtain ⟨h₀,h₁⟩ := (hn.arc hp ht).mp hi
  obtain ⟨a,b⟩ := loc_mem hi
  rw [t1_add] at b
  change Q.t0 + j < _ at a
  obtain ⟨ha,_,hb⟩ := hn.ends
  obtain ⟨k,hk⟩ := hp.time
  have h₃ : (j:ℝ) = J*(k:ℝ) := by exact_mod_cast hk
  obtain ⟨i,he⟩ := clock_mod (J:=J) V.1 t
  have h₄ : V.1.t1 < V.1.t0 + J := add_lt_add_left (cb_len V) _
  refine period_unique (J:=J) (x:=t) (i:=-round ((t - ((shift z j Q).t0 +
    (shift z j Q).len/2)) / J)) (j:=i+k) ?_ ?_ ?_ ?_
  · unfold locClock cdf; push_cast; ring
  · rw [he,h₃];push_cast;ring
  all_goals linarith

theorem Nest.tsub (hn : Nest V.1 Q) (hp : Periodic d J z j)
    (hi : inT (shift z j Q) J t) : inT V.1 J t := by
  rw [hp.arc,inT_ex] at hi
  obtain ⟨i,hi,hl⟩ := hi
  exact (inT_ex _ _).mpr ⟨i,hn.ends.1.trans hi,hl.trans hn.ends.2.2⟩

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.Nest.time

