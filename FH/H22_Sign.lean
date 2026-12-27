import FH.H22_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def Sign (U : Ultrafilter V22.Trial) (ws : ℕ → Wit) (σ : ℝ) :=
  ∀ᶠ v in (U : Filter V22.Trial), FHE.SgnOk σ ((ws v.1).m:ℝ)

theorem choice (U : Ultrafilter V22.Trial) (ws : ℕ → Wit) : ∃ σ, Sign U ws σ := by
  have y : ∀ᶠ v in (U : Filter V22.Trial), FHE.SgnOk 1 ((ws v.1).m:ℝ) ∨
      FHE.SgnOk (-1) ((ws v.1).m:ℝ) := by
    apply Eventually.of_forall
    intro v
    rcases le_total 0 ((ws v.1).m:ℝ) with p|p
    · exact Or.inl ⟨Or.inl rfl,by rw [abs_of_nonneg p,one_mul]⟩
    · exact Or.inr ⟨Or.inr rfl,by rw [abs_of_nonpos p,neg_one_mul]⟩
  rcases Ultrafilter.eventually_or.mp y with a|a
  · exact ⟨_,a⟩
  · exact ⟨_,a⟩

theorem Sign.out {l : FluxSys} (s : Sign U ws σ) (h : V22.Selected rk cs ws es n U)
    (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (f : V22.Regular cs) (x : V22.Trace cs ws l N) : FHE.SgnOk σ l.tot := by
  have e := (x.total r).comp h.top
  obtain ⟨_,p⟩ := Eventually.exists s
  refine ⟨p.1,tendsto_nhds_unique ((e.const_mul σ).congr' ?_) e.abs⟩
  filter_upwards [s] with v y
  have d := one_pos.trans (f.large v.1)
  have a : 0 < (cs v.1).a := amp_pos _ _ d
  simp only [Function.comp_apply,abs_div,abs_of_pos (by positivity : 0 < (cs v.1).a*(cs v.1).D^2),
    ←mul_div_assoc,y.2]

#print axioms Sign.out
end FH.H22
