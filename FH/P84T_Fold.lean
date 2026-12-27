import FH.P84T_Plan
noncomputable section
namespace P84T
open FH Classical
open FHG.Anchor (Copy offset)
variable {d J : ℕ} {G : FHG.Graph} {Q : Box}

def addr (G : FHG.Graph) (e : Fin G.E) (b : Bool) :=
  if b then (G.edge e).hd else (G.edge e).tl

def orig (G : FHG.Graph) (e : Fin G.E) (b : Bool) :=
  if b then (G.edge e).hd₀ else (G.edge e).tl₀

def space (d : ℕ) (c : Copy) : Site := (c.1*d,c.2.1*d)
def clock (J : ℕ) (c : Copy) : ℤ := c.2.2 * J
def image (d J : ℕ) (c : Copy) := slide (space d c) (clock J c)
def liftPt (d J : ℕ) (c : Copy) (p : Site × ℝ) : Site × ℝ :=
  (p.1 + space d c,p.2 + clock J c)

theorem image_site (x : FHG.Node) (c : Copy) : (image d J c x).site = x.site + space d c := by
  cases x <;> rfl

theorem image_time (x : FHG.Node) (c : Copy) : (image d J c x).time = x.time + clock J c := by
  cases x <;> simp [image,slide,FHG.Node.time]

theorem image_phys (x : FHG.Node) (c : Copy) : (image d J c x).isPhys = x.isPhys := by
  cases x <;> rfl

theorem image_add (x : FHG.Node) (c k : Copy) :
    image d J (c+k) x = image d J c (image d J k x) := by
  have s : space d (c+k) = space d k + space d c := by
    ext <;> simp [space] <;> ring
  have t : clock J (c+k) = clock J k + clock J c := by simp [clock]; ring
  cases x <;> simp [image,slide,s,t,add_assoc,Option.map_map,Function.comp_def]

theorem hist_image (x : FHG.Node) (c : Copy) (p : Site × ℝ)
    (u : FHGR.U.EndH x p) : FHGR.U.EndH (image d J c x) (liftPt d J c p) := by
  cases x with
  | station => simp [image,slide,liftPt,FHGR.U.EndH] at *; assumption
  | phys a t v w s b =>
    cases b <;> simp [image,slide,liftPt,FHGR.U.EndH,Int.floor_add_intCast,Int.ceil_add_intCast] at * <;> assumption

def Legal (x : FHG.Node) : Prop := match x with
  | .station .. => True
  | .phys _ u _ _ s b => (s = 0 ∨ s = 1 ∨ s = -1) ∧
    ∀ j, b = some j → |u - (j:ℝ)| ≤ η/2 ∧ s = 0

theorem legal_image (x : FHG.Node) (c : Copy) (u : Legal x) : Legal (image d J c x) := by
  cases x with
  | station => trivial
  | phys a t v w s b =>
    cases b <;> simp [image,slide,Legal] at * <;> exact u

/-- Windings are measured relative to each immutable edge representative.
A based endpoint can move to the other side of a time seam on recutting. -/
structure Fold (d J : ℕ) (G : FHG.Graph) where
  wind : Fin G.E → Bool → Copy
  dom : ∀ v, (G.node v).site ∈ (FHG.tbox d 1).sites ∧ 0 ≤ (G.node v).time ∧ (G.node v).time < J
  lab : ∀ e, (G.edge e).ne = -1 ∨ (G.edge e).ne = 0 ∨ (G.edge e).ne = 1
  kind : ∀ e, FHG.EdgeKind (G.edge e).tl₀ (G.edge e).hd₀
  ends : ∀ e b, let x := image d J (wind e b) (tip G e b)
                x.site = (orig G e b).1 ∧ |x.time - (orig G e b).2| ≤ 1 + η/2 ∧
                FHGR.U.EndH x (orig G e b)
  legal : ∀ v, Legal (G.node v)
  single : ∀ v x t l r s j, G.node v = .phys x t l r s (some j) →
    ∀ e f b c, addr G e b = v → addr G f c = v → e = f ∧ b = c
  dist : ∀ v v', v ≠ v' → (G.node v).isPhys = true → (G.node v').isPhys = true →
    (G.node v).site = (G.node v').site → (G.node v).time ≠ (G.node v').time
  rule : ∀ v, FHG.LocalRule G v
  live : FHGR.U.NoIso G

theorem period_unique {x y p : ℝ} {c k : ℤ} (h : 0 ≤ x ∧ x < p)
    (l : 0 ≤ y ∧ y < p) (e : x + c*p = y + k*p) : c = k ∧ x = y := by
  have pos : 0 < p := by linarith
  have u : c = k := by
    rcases lt_trichotomy c k with q|q|q
    · have r : (c:ℝ)+1 ≤ k := by exact_mod_cast (show c+1 ≤ k by omega)
      nlinarith [mul_le_mul_of_nonneg_right r pos.le]
    · exact q
    have r : (k:ℝ)+1 ≤ c := by exact_mod_cast (show k+1 ≤ c by omega)
    nlinarith [mul_le_mul_of_nonneg_right r pos.le]
  exact ⟨u,by rw [u] at e; linarith⟩

theorem spatial_unique {x y : Site} {c k : Copy} (h : x ∈ (FHG.tbox d 1).sites)
    (l : y ∈ (FHG.tbox d 1).sites) (e : x + space d c = y + space d k) :
    c.1 = k.1 ∧ c.2.1 = k.2.1 ∧ x = y := by
  rw [R4.mem_bx] at h l
  simp only [Prod.ext_iff,space,Prod.fst_add,Prod.snd_add] at e
  obtain ⟨a,b⟩ := period_unique (p:=(d:ℝ)) (x:=x.1) (y:=y.1) (c:=c.1) (k:=k.1)
    (by exact_mod_cast h.1) (by exact_mod_cast l.1) (by exact_mod_cast e.1)
  obtain ⟨f,g⟩ := period_unique (p:=(d:ℝ)) (x:=x.2) (y:=y.2) (c:=c.2.1) (k:=k.2.1)
    (by exact_mod_cast h.2) (by exact_mod_cast l.2) (by exact_mod_cast e.2)
  exact ⟨a,f,Prod.ext (by exact_mod_cast b) (by exact_mod_cast g)⟩

namespace Fold
variable (A : Fold d J G)

def node (v : Copy × Fin G.N) := image d J v.1 (G.node v.2)

theorem separate (v w : Copy × Fin G.N)
    (u : (node (d:=d) (J:=J) (G:=G) v).isPhys = true)
    (z : (node (d:=d) (J:=J) (G:=G) w).isPhys = true)
    (s : (node (d:=d) (J:=J) (G:=G) v).site = (node (d:=d) (J:=J) (G:=G) w).site)
    (t : (node (d:=d) (J:=J) (G:=G) v).time = (node (d:=d) (J:=J) (G:=G) w).time)
    (H : Fold d J G) : v = w := by
  simp only [node,image_site,image_time,image_phys,clock,Int.cast_mul,Int.cast_natCast] at *
  obtain ⟨x,y,q⟩ := spatial_unique (H.dom _).1 (H.dom _).1 s
  obtain ⟨a,b⟩ := period_unique (H.dom _).2 (H.dom _).2 t
  exact Prod.ext (Prod.ext x (Prod.ext y a)) (by by_contra ne;exact H.dist _ _ ne u z q b)

#print axioms separate
#print axioms hist_image
#print axioms legal_image
end Fold
end P84T
