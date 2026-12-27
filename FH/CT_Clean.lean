import FH.CT_Sync
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}

variable {X Y : Finset (RC d J)} {η : Hs d} {η' : Hs e}
    {x : Pl d} {t : ℝ} {a : Ac d}


def Apart (a b : ℝ × Ac d) : Prop :=
  a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1

lemma Apart.symm {a b : ℝ × Ac d} (h : Apart a b) : Apart b a :=
  fun q v hv u hu p => h q.symm u hu v hv p.symm

lemma Apart.fwd (A : Tile d J L) (B : Tile e K L) {a b : ℝ × Ac d}
    (h : Apart a b) (u : A.Safe a.2) (v : A.Safe b.2) :
    Apart (A.tick B a) (A.tick B b) := by
  intro p x hx y hy
  change x ∈ uo (A.act B a.2) at hx
  change y ∈ uo (A.act B b.2) at hy
  rw [u.units] at hx; rw [v.units] at hy
  obtain ⟨x,mx,rfl⟩ := List.mem_map.1 hx
  obtain ⟨y,my,rfl⟩ := List.mem_map.1 hy
  exact fun q => h (add_right_cancel p) x mx y my
    ((A.s.spatial B.s).inj (u x mx) (v y my) q)

lemma unique (h : Can J η) : (acs η).Nodup :=
  (srt_pw h).imp fun x y => x.ne (congrArg key y)

lemma distinct (h : Can J η) {a b : ℝ × Ac d} (ha : a ∈ acs η) (hb : b ∈ acs η)
    (p : a ≠ b) : Apart a b := by
  obtain ⟨i,rfl⟩ := mem_acs.1 ha
  obtain ⟨j,rfl⟩ := mem_acs.1 hb
  exact h.dj i j (fun q => p (by rw [q]))

lemma no_collision (A : Tile d J L) (B : Tile e K L) {a b : ℝ × Ac d}
    (u : A.Safe a.2) (v : A.Safe b.2) (p : A.tick B a = A.tick B b) : a = b := by
  have c := congrArg (B.tick A) p
  rwa [tick_back B u,tick_back B v] at c

end Tile
#print axioms Tile.Apart.fwd
end FH.CT
