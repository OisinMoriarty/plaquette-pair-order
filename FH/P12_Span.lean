/- The nonexceptional bands give a uniform common decision for every footprint of one short edge. -/
import FH.P12_Apex
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

def Stable (W : Panel) (V : Box) (u : Node) (D : ℝ) :=
  ∀ y ∈ Q3 (FH.pt u) D, hit W V y ↔ hit W V (FH.pt u)

theorem stable (hw : Fits W V T) (hn : |nrm T.f (FH.pt u)-facePlane V T.f| ≤ 4)
    (hd : 4 ≤ D) (hl : D+4 ≤ L)
    (h : W.index V ∉ bands (base W.dir u) L W.along W.tall) :
    Stable W V u D := by
  have hh := normal_anchor hw u hn (L:=L) (by exact_mod_cast (show 8 ≤ (L:ℝ) by linarith))
  have hp : FH.pt u ∈ Q3 (FH.pt u) D := by simp [Q3];linarith
  obtain ⟨h₁,h₂,h₃,h₄⟩ := offsets hw.duration V
  intro y hy
  rw [gate_iff,gate_iff]
  have hx := close_proj W.dir hl hp
  have hz := close_proj W.dir hl hy
  exact ⟨gate_of_not_mem hh h₁ h₂ h₃ h₄ hz hx h,gate_of_not_mem hh h₁ h₂ h₃ h₄ hx hz h⟩

theorem short_space (h : Short u v) :
    |(v.site.1:ℝ)-u.site.1| ≤ 1 ∧ |(v.site.2:ℝ)-u.site.2| ≤ 1 :=
  ⟨by exact_mod_cast h.x,by exact_mod_cast h.y⟩

theorem head_close (h : Short u v) (hd : 4 ≤ D) : FH.pt v ∈ Q3 (FH.pt u) D :=
  ⟨(short_space h).1.trans (by linarith),(short_space h).2.trans (by linarith),h.t.trans hd⟩

theorem mid_close (h : Short u v) (hd : 4 ≤ D) :
    st (upperEnd u.site v.site) (mid u v) ∈ Q3 (FH.pt u) D := by
  have h₁ : |(max u.site.1 v.site.1:ℤ)-u.site.1| ≤ 1 := by
    rw [abs_le];have := abs_le.mp h.x;omega
  have h₂ : |(max u.site.2 v.site.2:ℤ)-u.site.2| ≤ 1 := by
    rw [abs_le];have := abs_le.mp h.y;omega
  refine ⟨le_trans ?_ (by linarith : (1:ℝ) ≤ D),le_trans ?_ (by linarith : (1:ℝ) ≤ D),?_⟩
  · simp only [st,upperEnd,FH.pt];exact_mod_cast h₁
  · simp only [st,upperEnd,FH.pt];exact_mod_cast h₂
  · change |mid u v-u.time| ≤ D
    rw [abs_le,mid]
    constructor <;> linarith [abs_le.mp h.t]

theorem head_normal (h : Short u v) (f : Face) :
    |nrm f (FH.pt v)-nrm f (FH.pt u)| ≤ 4 := by
  have h₁ := short_space h
  cases f <;> simp only [nrm,FH.pt] <;> linarith [h.t]

#print axioms stable
#print axioms mid_close
end FH.QG.SH.MF.Tr.R12
