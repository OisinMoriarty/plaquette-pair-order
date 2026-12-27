/-
The lateral opening of one marked slab for the graph and the tests of P84R_SlabDef,
from the matching of the tests (`Seen`), with constant 23 + 256 τ.
-/
import FH.P84L_Mass
import FH.P84L_Graph
import FH.P84R_SlabMeas
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.DT FH.P84R Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose pack)
open FH.T (pull)
local notation "er" => ENNReal.ofReal
attribute [local irreducible] FHG.cps
variable {q : World} {ℓ j : ℕ} {δ ε : ℝ}

section Slabs
variable (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R)

/-- the nodes of the opened torus in slab j -/
def slabNodes (δ : ℝ) (j : ℕ) : List Timed :=
  between (seamAt p.A.2.2 q.L δ j) (seamAt p.A.2.2 q.L δ (j+1)) (a.nodes p δ)

/-- the tests read by the open cube -/
def tests (δ : ℝ) (j : ℕ) (i k : PA.KT q.L) (Ls : List Ev) (fl : FreeList) : ℝ≥0∞ :=
  ((a.packet p δ j).map fun F => F.prob (pull q.rk) q.P ⊤
    ⟨(p.board δ j).slab,wall q.L (p.A.1,p.A.2.1) i k Ls,a.slabGraph p δ,fl,false⟩).prod

/-- The matching of the tests of slab j. -/
def Matched (δ : ℝ) (j : ℕ) : Prop := ∀ i k : PA.KT q.L,
  Seen q.L q.L (P84A.level p.A.2.2 q.L j) δ (slabNodes a p δ j) (p.A.1,p.A.2.1)
    (spanLoad (a.slabTest p δ) (seamAt p.A.2.2 q.L δ) j (j+1)) i k
    (expW (-(q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ)))) (tests a p δ j i k)

/-- the kernel of the cube is at most the largest block, up to the charge of the full edges -/
theorem kernel_block (src : ∀ v, (a.G.node v).src = 0) (i k : PA.KT q.L) (Ls : List Ev)
    (un : Unrestr (p.board δ j).slab (wall q.L (p.A.1,p.A.2.1) i k Ls)) :
    FHG.kernelF q.P 0 0 (FHG.PhiOnM q.Φ (p.board δ j).slab .open_ (a.slabGraph p δ).marks)
      (p.board δ j).slab (perW i) (perW k)
      (FHG.presG (p.board δ j).slab (wall q.L (p.A.1,p.A.2.1) i k Ls) (a.slabGraph p δ))
      (tests a p δ j i k Ls) ≤
    expW (q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ)) *
      a.block p δ (a.slabGraph p δ) j := by
  set Q := (p.board δ j).slab
  set G := a.slabGraph p δ with hG
  set lam := wall q.L (p.A.1,p.A.2.1) i k Ls with hl
  have b := le_iSup (fun lam : {lam : Record // FHG.Unrestr Q lam} =>
    expW (-(dispensed (a.packet p δ j))) * q.cell Q lam.1 G (a.packet p δ j)) ⟨lam,un⟩
  change _ ≤ a.block p δ G j at b
  refine le_trans ?_ (mul_le_mul_left' b _)
  have n0 : FHG.nSrc Q G = 0 := no_source src _ _
  have x0 : FHG.edgeX Q 1 G (fun _ => 0) = 0 := by
    unfold FHG.edgeX
    refine Finset.sum_eq_zero fun e _ => ?_
    split <;> simp
  have c0 : (∑ e, if FHG.Full Q G e then (G.edge e).charge else 0) = q.Λ*FHG.nFull Q G := by
    rw [← Finset.sum_filter,Finset.sum_congr rfl fun e _ => a.slab_charge p e,Finset.sum_const,
      nsmul_eq_mul,mul_comm]
    rfl
  dsimp only
  unfold World.cell FHG.Zw FHG.ZG
  rw [n0,x0,c0]
  have e : (fun fl => (((a.packet p δ j).map fun F => F.prob (pull q.rk) q.P ⊤
      ⟨Q,lam,G,fl,false⟩).prod * 1)) = tests a p δ j i k Ls := by
    funext fl; rw [mul_one]; rfl
  rw [e]
  have one : FHG.er (0^0*Real.exp 0) = 1 := by simp [FHG.er]
  rw [one,one_mul,← mul_assoc,← mul_assoc]
  have u : expW (q.Λ*FHG.nFull Q G) * expW (-(dispensed (a.packet p δ j))) *
      FHG.er (Real.exp (-(q.Λ*FHG.nFull Q G) +
        ((a.packet p δ j).map fun F => F.rho * F.r^(3/2:ℝ)).sum)) = 1 := by
    change _ * _ * expW _ = 1
    rw [expW_add,expW_add,← expW_zero]
    congr 1
    unfold dispensed
    ring
  rw [u,one_mul]
  exact le_rfl

theorem slab_setting (hΦ : FHGR.U.PotOkM ε q.Φ) (loose : Loose q.Φ) (even : Even q.L)
    (hj : j < q.J/q.L) (δ0 : 0 < δ) (δ1 : δ < 1) (sf : Safe a.G δ) :
    Setting q.L q.J q.L (P84A.level p.A.2.2 q.L j) δ ε (p.A.1,p.A.2.1) (p.board δ j).slab q.Φ
      a.G (a.slabGraph p δ) (slabNodes a p δ j) := by
  have L128 := p.grid.Lpos
  have L0 : 0 < q.L := by omega
  have J0 := p.grid.Jpos
  have JL : q.L ≤ q.J := p.grid.jge
  have ins := p.inside
  have top : (j+1)*q.L ≤ q.J := (Nat.mul_le_mul_right q.L hj).trans_eq p.grid.cyc
  have top' : ((j:ℤ)+1)*q.L ≤ q.J := by exact_mod_cast top
  have j0 : 0 ≤ (j:ℤ)*q.L := by positivity
  have JL' : (q.L:ℤ) ≤ q.J := by exact_mod_cast JL
  have next : P84A.level p.A.2.2 q.L j + q.L = P84A.level p.A.2.2 q.L (j+1) := by
    unfold P84A.level; push_cast; ring
  have low : -2*(q.J:ℤ) ≤ P84A.level p.A.2.2 q.L j := by unfold P84A.level; linarith [ins.2.2.1]
  have high : P84A.level p.A.2.2 q.L j + q.L ≤ 3*(q.J:ℤ) := by unfold P84A.level; linarith [ins.2.2.2]
  have t0 : (p.board δ j).slab.t0 = P84A.offset (P84A.level p.A.2.2 q.L j) δ := by
    change (p.A.2.2:ℝ)+δ+j*(q.L:ℝ) = _
    unfold P84A.offset P84A.level; push_cast; ring
  have t1 : (p.board δ j).slab.t1 = P84A.offset (P84A.level p.A.2.2 q.L j + q.L) δ := by
    change (p.A.2.2:ℝ)+δ+j*(q.L:ℝ)+q.L = _
    unfold P84A.offset P84A.level; push_cast; ring
  have dom : Domain q.L (p.A.1,p.A.2.1) (P84A.level p.A.2.2 q.L j) (P84A.level p.A.2.2 q.L j + q.L) δ
      (p.board δ j).slab := ⟨rfl,t0,t1,ins.1,ins.2.1⟩
  have sl : Slab q.L q.J a.G (p.A.1,p.A.2.1) p.A.2.2 δ (seamAt p.A.2.2 q.L δ j)
      (seamAt p.A.2.2 q.L δ (j+1)) (p.board δ j).slab := by
    refine ⟨L0,J0,rfl,t0,by rw [t1,next]; rfl,?_,?_,?_⟩
    · unfold seamAt
      refine offset_mono ?_
      unfold P84A.level; linarith
    · unfold seamAt P84A.offset P84A.level
      have : (((j:ℤ)+1)*q.L:ℤ) ≤ ((q.J:ℤ):ℝ) := by exact_mod_cast top'
      push_cast at this ⊢
      linarith
    · intro v k e
      refine sf v (P84A.level p.A.2.2 q.L j - k) ?_
      unfold seamAt P84A.offset at e
      push_cast; linarith
  have cov := (a.slab_window p.A δ).1.cover (p.inner hj δ0 δ1)
  refine ⟨hΦ,loose,even,by omega,J0,low,high,δ0,δ1,⟨rfl,rfl,rfl,rfl⟩,dom,P84T.based a.A,
    nodes_match sl cov _,fun X i => marks_match sl cov _ ?_ ?_ i⟩
  · intro x hx
    have h := mem_bxS.mp (dom.sites ▸ hx)
    have := ins.1; have := ins.2.1
    dsimp only at h
    unfold FHG.winS
    omega
  · intro s h0 h1
    have l : -2*(q.J:ℝ) ≤ P84A.level p.A.2.2 q.L j := by exact_mod_cast low
    have h : (P84A.level p.A.2.2 q.L (j+1):ℝ) + 1 ≤ 3*q.J := by
      have : P84A.level p.A.2.2 q.L (j+1) + 1 ≤ 3*(q.J:ℤ) := by
        unfold P84A.level; push_cast; linarith [ins.2.2.2]
      exact_mod_cast this
    unfold seamAt P84A.offset at h0 h1
    exact ⟨by linarith,by linarith⟩

/-- **The lateral opening of one marked slab**, from the matching of its tests. -/
theorem mark_of (hΦ : FHGR.U.PotOkM ε q.Φ) (loose : Loose q.Φ) (even : Even q.L)
    (δ0 : 0 < δ) (δ1 : δ < 1) (sf : Safe a.G δ) (src : ∀ v, (a.G.node v).src = 0)
    (hj : j ∈ p.marks δ) (m : Matched a p δ j) :
    a.V p δ (a.slabTest p δ) j (j+1) ≤
      expW ((23+256*q.P.τ)*(q.L:ℝ)^2) * a.block p δ (a.slabGraph p δ) j := by
  have L128 := p.grid.Lpos
  have L0 : 0 < q.L := by omega
  have st := slab_setting a p hΦ loose even (p.grid.marked_lt hj) δ0 δ1 sf
  have next : P84A.level p.A.2.2 q.L (j+1) = P84A.level p.A.2.2 q.L j + q.L := by
    unfold P84A.level; push_cast; ring
  have one (i k : PA.KT q.L) : loadedW q.P a.Ψ q.L (P84A.level p.A.2.2 q.L j) (P84A.level p.A.2.2 q.L (j+1)) δ
      (between (seamAt p.A.2.2 q.L δ j) (seamAt p.A.2.2 q.L δ (j+1)) (a.nodes p δ))
      (spanLoad (a.slabTest p δ) (seamAt p.A.2.2 q.L δ) j (j+1)) i k ≤
      expW ((19+256*q.P.τ)*(q.L:ℝ)^2) * a.block p δ (a.slabGraph p δ) j := by
    rw [next]
    have h := st.mass (P:=q.P) L0 (spanLoad_meas (a.slab_meas p δ) _ _ _) (m i k)
      (B:=expW (q.Λ*FHG.nFull (p.board δ j).slab (a.slabGraph p δ)) *
        a.block p δ (a.slabGraph p δ) j) fun Ls hLs =>
        kernel_block a p src i k Ls (wall_free (by omega) st.box hLs)
    refine h.trans (le_of_eq ?_)
    change expW _ * expW _ * (expW _ * _) * expW _ = _
    have g (x y z w : ℝ) (B : ℝ≥0∞) : expW x * expW y * (expW z * B) * expW w =
        expW (x+y+z+w) * B := by
      rw [← expW_add,← expW_add,← expW_add]; ring
    rw [g]
    congr 2
    ring
  have card : ((Fintype.card (PA.KT q.L):ℕ):ℝ≥0∞) ≤ expW (2*(q.L:ℝ)^2) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (dim q.L)
  unfold Stage.V spanV
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => one i k).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul' card (mul_le_mul_right' card _)).trans (le_of_eq ?_)
  rw [← mul_assoc,← mul_assoc,expW_add,expW_add]
  congr 2
  ring
end Slabs

#print axioms kernel_block
#print axioms slab_setting
#print axioms mark_of
end FH.P84L
