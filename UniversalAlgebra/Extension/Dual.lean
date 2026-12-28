import UniversalAlgebra.Extension.Polarity
namespace UniversalAlgebra.Horn
universe u v w
variable {X : Type u} {Y : Type v} {Z : Type w}
namespace Frame
variable {F : Frame X} {G : Frame Y} {H : Frame Z}

/-- Exact lifting of the three possible positions in a ternary relation. -/
structure BoundedMap (F : Frame X) (G : Frame Y) where
  f : X → Y
  mono : ∀ {x y}, F.le x y → G.le (f x) (f y)
  unit : ∀ x, G.le (f x) G.unit ↔ F.le x F.unit
  forth : ∀ {x y z}, F.R x y z → G.R (f x) (f y) (f z)
  back₃ : ∀ {x y z}, G.R x y (f z) → ∃ a b, f a = x ∧ f b = y ∧ F.R a b z
  back₂ : ∀ {x y z}, G.R x (f y) z → ∃ a c, f a = x ∧ f c = z ∧ F.R a y c
  back₁ : ∀ {x y z}, G.R (f x) y z → ∃ b c, f b = y ∧ f c = z ∧ F.R x b c
namespace BoundedMap
variable (p : BoundedMap F G)
def pull (a : G.Down) : F.Down := ⟨a.mem ∘ p.f,fun k h => a.lower (p.mono k) h⟩
def identity (F : Frame X) : BoundedMap F F :=
  ⟨id,fun e => e,fun _ => Iff.rfl,fun e => e,fun h => ⟨_,_,rfl,rfl,h⟩,
    fun h => ⟨_,_,rfl,rfl,h⟩,fun h => ⟨_,_,rfl,rfl,h⟩⟩
def comp (q : BoundedMap G H) : BoundedMap F H where
  f := q.f ∘ p.f
  mono h := q.mono (p.mono h)
  unit _ := (q.unit _).trans (p.unit _)
  forth h := q.forth (p.forth h)
  back₃ := by
    intro x y z h
    obtain ⟨a,b,rfl,rfl,k⟩ := q.back₃ h
    obtain ⟨c,d,rfl,rfl,l⟩ := p.back₃ k
    exact ⟨c,d,rfl,rfl,l⟩
  back₂ := by
    intro x y z h
    obtain ⟨a,b,rfl,rfl,k⟩ := q.back₂ h
    obtain ⟨c,d,rfl,rfl,l⟩ := p.back₂ k
    exact ⟨c,d,rfl,rfl,l⟩
  back₁ := by
    intro x y z h
    obtain ⟨a,b,rfl,rfl,k⟩ := q.back₁ h
    obtain ⟨c,d,rfl,rfl,l⟩ := p.back₁ k
    exact ⟨c,d,rfl,rfl,l⟩
theorem contravariant (q : BoundedMap G H) : (p.comp q).pull = p.pull ∘ q.pull := rfl
theorem one : p.pull (G.principal G.unit) = F.principal F.unit := Down.ext p.unit
theorem meet (a b : G.Down) : p.pull (a.cap b) = (p.pull a).cap (p.pull b) := rfl
theorem join (a b : G.Down) : p.pull (a.cup b) = (p.pull a).cup (p.pull b) := rfl
theorem fusion (a b : G.Down) : p.pull (a.fusion b) = (p.pull a).fusion (p.pull b) := by
  apply Down.ext
  intro z
  constructor
  · rintro ⟨x,y,i,j,h⟩
    obtain ⟨r,s,rfl,rfl,k⟩ := p.back₃ h
    exact ⟨r,s,i,j,k⟩
  · rintro ⟨x,y,i,j,h⟩
    exact ⟨_,_,i,j,p.forth h⟩
theorem left (a b : G.Down) : p.pull (a.leftRes b) = (p.pull a).leftRes (p.pull b) := by
  apply Down.ext
  intro y
  refine ⟨fun h x z k r => h _ _ k (p.forth r),?_⟩
  intro h x z k r
  obtain ⟨u,v,rfl,rfl,t⟩ := p.back₂ r
  exact h u v k t
theorem right (a b : G.Down) : p.pull (a.rightRes b) = (p.pull a).rightRes (p.pull b) := by
  apply Down.ext
  intro x
  refine ⟨fun h y z k r => h _ _ k (p.forth r),?_⟩
  intro h y z k r
  obtain ⟨u,v,rfl,rfl,t⟩ := p.back₁ r
  exact h u v k t

def algebraHom (a : F.Assoc) (b : G.Assoc) :
    @ResiduatedLattice.Hom G.Down F.Down (G.complex b) (F.complex a) :=
  letI := G.complex b
  letI := F.complex a
  ResiduatedLattice.Hom.mk p.pull p.meet p.join p.fusion p.left p.right p.one

theorem faithful (q : BoundedMap F G) (h : p.pull = q.pull) : p = q := by
  have e : p.f = q.f := by
    funext x
    have k (y) := congrArg (fun g : G.Down → F.Down => (g (G.principal y)).mem x) h
    exact G.antisymm _ _ (Eq.mpr (k (q.f x)) (G.refl _)) (Eq.mp (k (p.f x)) (G.refl _))
  cases p; cases q; cases e; rfl
end BoundedMap

/-- In the discrete case arbitrary unions and complements recover the point map. -/
structure Discrete (F : Frame X) : Prop where
  eq : ∀ {x y}, F.le x y → x = y
namespace Discrete
variable (d : Discrete F) (e : Discrete G)
def set (d : Discrete F) (s : X → Prop) : F.Down :=
  ⟨s,fun h k => (d.eq h).symm ▸ k⟩
structure Morphism (d : Discrete F) (e : Discrete G) where
  map : G.Down → F.Down
  points : ∀ (a : G.Down) x, (map a).mem x ↔ ∃ y, a.mem y ∧ (map (e.set (· = y))).mem x
  neg : ∀ (a : G.Down) x, (map (e.set (fun y => ¬ a.mem y))).mem x ↔ ¬ (map a).mem x
  top : ∀ x, (map (e.set (fun _ => True))).mem x
  one : map (G.principal G.unit) = F.principal F.unit
  mul : ∀ a b, map (a.fusion b) = (map a).fusion (map b)
  left : ∀ a b, map (a.leftRes b) = (map a).leftRes (map b)
  right : ∀ a b, map (a.rightRes b) = (map a).rightRes (map b)
variable {d e}
theorem represent (m : Morphism d e) : ∃ p : BoundedMap F G, p.pull = m.map := by
  obtain ⟨f,h⟩ := Classical.skolem.mp fun x => (m.points _ _).mp (m.top x)
  have eq (a : G.Down) (x) : (m.map a).mem x ↔ a.mem (f x) := by
    refine ⟨fun k => Classical.byContradiction fun n => ?_,fun k => (m.points _ _).mpr ⟨_,k,(h x).2⟩⟩
    exact (m.neg a x).mp ((m.points _ _).mpr ⟨f x,n,(h x).2⟩) k
  have p (a b : G.Down) (z) := (eq (a.fusion b) z).symm
  simp only [m.mul] at p
  let r : BoundedMap F G := {
    f := f
    mono := fun k => by rw [d.eq k]; exact G.refl _
    unit := fun x => by exact (eq (G.principal G.unit) x).symm.trans (Iff.of_eq (congrArg (fun a => a.mem x) m.one))
    forth := by
      intro x y z k
      obtain ⟨a,b,i,j,t⟩ := (p (e.set (· = f x)) (e.set (· = f y)) z).mpr
        ⟨x,y,(eq _ _).mpr rfl,(eq _ _).mpr rfl,k⟩
      change a = f x at i
      change b = f y at j
      rwa [← i,← j]
    back₃ := by
      intro x y z k
      obtain ⟨a,b,i,j,t⟩ := (p (e.set (· = x)) (e.set (· = y)) z).mp ⟨x,y,rfl,rfl,k⟩
      exact ⟨a,b,(eq _ _).mp i,(eq _ _).mp j,t⟩
    back₂ := by
      intro x y z k
      apply Classical.byContradiction
      intro n
      let a := e.set (· = x)
      let b := e.set (· ≠ z)
      have g : (m.map (a.leftRes b)).mem y := by
        rw [m.left]
        exact fun r s i j => (eq b s).mpr fun t => n ⟨r,s,(eq a r).mp i,t,j⟩
      exact (eq _ _).mp g x z rfl k rfl
    back₁ := by
      intro x y z k
      apply Classical.byContradiction
      intro n
      let a := e.set (· = y)
      let b := e.set (· ≠ z)
      have g : (m.map (b.rightRes a)).mem x := by
        rw [m.right]
        exact fun r s i j => (eq b s).mpr fun t => n ⟨r,s,(eq a r).mp i,t,j⟩
      exact (eq _ _).mp g y z rfl k rfl }
  exact ⟨r,funext fun a => Down.ext fun x => (eq a x).symm⟩
def inverseImage (d : Discrete F) (e : Discrete G) (p : BoundedMap F G) : Morphism d e where
  map := p.pull
  points _ _ := ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨y,h,k⟩; change p.f _ = y at k; subst y; exact h⟩
  neg _ _ := Iff.rfl
  top _ := trivial
  one := p.one
  mul := p.fusion
  left := p.left
  right := p.right
end Discrete
end Frame
end UniversalAlgebra.Horn
