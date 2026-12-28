import UniversalAlgebra.Extension.Polarity
namespace UniversalAlgebra.Horn
universe u
structure Bounded (X : Type u) where
  le : X → X → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  anti : ∀ {a b}, le a b → le b a → a = b
  top : X
  bot : X
  meet : X → X → X
  join : X → X → X
  hi : ∀ a, le a top
  lo : ∀ a, le bot a
  glb : ∀ a b c, le a (meet b c) ↔ le a b ∧ le a c
  lub : ∀ a b c, le (join a b) c ↔ le a c ∧ le b c

namespace Bounded
open CompleteOrder Polarity
variable {X : Type u} (B : Bounded X)
structure Filter where
  has : X → Prop
  up : ∀ {a b}, has a → B.le a b → has b
  full : has B.top
  both : ∀ {a b}, has a → has b → has (B.meet a b)
structure Ideal where
  has : X → Prop
  down : ∀ {a b}, has b → B.le a b → has a
  full : has B.bot
  both : ∀ {a b}, has a → has b → has (B.join a b)
def principalF (x : X) : B.Filter :=
  ⟨B.le x,fun h k => B.trans h k,B.hi _,fun h k => (B.glb _ _ _).mpr ⟨h,k⟩⟩
def principalI (x : X) : B.Ideal :=
  ⟨fun y => B.le y x,fun h k => B.trans k h,B.lo _,fun h k => (B.lub _ _ _).mpr ⟨h,k⟩⟩
def pol : Polarity B.Filter B.Ideal := ⟨fun f i => ∃ x, f.has x ∧ i.has x⟩
abbrev Canonical := B.pol.Concept
def eta (x : X) : B.Canonical := B.pol.column (B.principalI x)
theorem mem (f : B.Filter) (x : X) : (B.eta x).mem f ↔ f.has x := by
  constructor
  · rintro ⟨z,h,k⟩; exact f.up h k
  · exact fun h => ⟨x,h,B.refl x⟩
theorem order (x y : X) : B.eta x ≤ B.eta y ↔ B.le x y :=
  ⟨fun h => (B.mem (B.principalF x) y).mp (h _ ((B.mem _ _).mpr (B.refl x))),
    fun h f k => (B.mem _ _).mpr (f.up ((B.mem _ _).mp k) h)⟩
theorem into (x : X) (i : B.Ideal) : B.eta x ≤ B.pol.column i ↔ i.has x := by
  constructor
  · intro h
    obtain ⟨z,k,l⟩ := h (B.principalF x) ((B.mem _ _).mpr (B.refl x))
    exact i.down l k
  · exact fun h f k => ⟨x,(B.mem _ _).mp k,h⟩

theorem byColumns {a b : B.Canonical}
    (h : ∀ i, b ≤ B.pol.column i → a ≤ B.pol.column i) : a ≤ b :=
  fun x k => b.stable x fun i g => h i g x k

theorem meet_eta (x y : X) : B.eta (B.meet x y) = CompleteOrder.meet (B.eta x) (B.eta y) := by
  obtain ⟨p,q⟩ := (B.glb _ _ _).mp (B.refl (B.meet x y))
  refine antisymm (le_meet.mpr ⟨(B.order _ _).mpr p,(B.order _ _).mpr q⟩) ?_
  have h := le_meet.mp (CompleteOrder.refl (CompleteOrder.meet (B.eta x) (B.eta y)))
  exact fun f k => (B.mem _ _).mpr (f.both ((B.mem _ _).mp (h.1 f k)) ((B.mem _ _).mp (h.2 f k)))
theorem join_eta (x y : X) : B.eta (B.join x y) = CompleteOrder.join (B.eta x) (B.eta y) := by
  obtain ⟨p,q⟩ := (B.lub _ _ _).mp (B.refl (B.join x y))
  refine antisymm (B.byColumns ?_) (join_le.mpr ⟨(B.order _ _).mpr p,(B.order _ _).mpr q⟩)
  intro i k
  exact (B.into _ _).mpr (i.both ((B.into _ _).mp (join_le.mp k).1) ((B.into _ _).mp (join_le.mp k).2))
theorem top_eta : B.eta B.top = CompleteOrder.top :=
  antisymm (le_top _) fun f _ => (B.mem _ _).mpr f.full
theorem bot_eta : B.eta B.bot = CompleteOrder.bot :=
  antisymm (B.byColumns fun i _ => (B.into _ _).mpr i.full) (bot_le _)

theorem closedRow (f : B.Filter) :
    B.pol.row f = iInf (fun x : {x // f.has x} => B.eta x.val) := by
  refine antisymm (le_iInf fun x => (row_le _ _).mpr ((B.mem _ _).mpr x.property)) ?_
  intro g h i k
  obtain ⟨x,p,q⟩ := k f rfl
  exact ⟨x,(B.mem _ _).mp (iInf_le (fun t : {x // f.has x} => B.eta t.val) ⟨x,p⟩ g h),q⟩
theorem openColumn (i : B.Ideal) :
    B.pol.column i = iSup (fun x : {x // i.has x} => B.eta x.val) := by
  refine antisymm ?_ (iSup_le fun x => (B.into _ _).mpr x.property)
  rintro f ⟨x,p,q⟩
  exact le_iSup (fun t : {x // i.has x} => B.eta t.val) ⟨x,q⟩ f ((B.mem _ _).mpr p)

inductive GenF (s : X → Prop) : X → Prop
  | seed {x} : s x → GenF s x
  | top : GenF s B.top
  | up {x y} : GenF s x → B.le x y → GenF s y
  | both {x y} : GenF s x → GenF s y → GenF s (B.meet x y)
inductive GenI (s : X → Prop) : X → Prop
  | seed {x} : s x → GenI s x
  | bot : GenI s B.bot
  | down {x y} : GenI s y → B.le x y → GenI s x
  | both {x y} : GenI s x → GenI s y → GenI s (B.join x y)
def genF (s : X → Prop) : B.Filter := ⟨B.GenF s,.up,.top,.both⟩
def genI (s : X → Prop) : B.Ideal := ⟨B.GenI s,.down,.bot,.both⟩

theorem finiteF {s : X → Prop} {x} (h : B.GenF s x) :
    ∃ l : List X, (∀ a ∈ l, s a) ∧ ∀ f : B.Filter, (∀ a ∈ l, f.has a) → f.has x := by
  induction h with
  | seed h => exact ⟨[_],by simpa,fun _ k => k _ (by simp)⟩
  | top => exact ⟨[],by simp,fun f _ => f.full⟩
  | up _ e ih =>
    obtain ⟨l,p,q⟩ := ih
    exact ⟨l,p,fun f k => f.up (q f k) e⟩
  | both _ _ i j =>
    obtain ⟨l,p,q⟩ := i
    obtain ⟨m,r,t⟩ := j
    exact ⟨l++m,fun a h => (List.mem_append.mp h).elim (p a) (r a),fun f k => f.both (q f fun a h => k a (List.mem_append_left _ h))
      (t f fun a h => k a (List.mem_append_right _ h))⟩
theorem finiteI {s : X → Prop} {x} (h : B.GenI s x) :
    ∃ l : List X, (∀ a ∈ l, s a) ∧ ∀ i : B.Ideal, (∀ a ∈ l, i.has a) → i.has x := by
  induction h with
  | seed h => exact ⟨[_],by simpa,fun _ k => k _ (by simp)⟩
  | bot => exact ⟨[],by simp,fun f _ => f.full⟩
  | down _ e ih =>
    obtain ⟨l,p,q⟩ := ih
    exact ⟨l,p,fun f k => f.down (q f k) e⟩
  | both _ _ i j =>
    obtain ⟨l,p,q⟩ := i
    obtain ⟨m,r,t⟩ := j
    exact ⟨l++m,fun a h => (List.mem_append.mp h).elim (p a) (r a),fun f k => f.both (q f fun a h => k a (List.mem_append_left _ h))
      (t f fun a h => k a (List.mem_append_right _ h))⟩

def inf (s : X → Prop) := iInf (fun x : Subtype s => B.eta x.val)
def sup (s : X → Prop) := iSup (fun x : Subtype s => B.eta x.val)
theorem compact (s t : X → Prop) (h : B.inf s ≤ B.sup t) :
    ∃ l m : List X, (∀ a ∈ l, s a) ∧ (∀ a ∈ m, t a) ∧ B.inf (· ∈ l) ≤ B.sup (· ∈ m) := by
  have c : B.pol.row (B.genF s) ≤ B.pol.column (B.genI t) :=
    CompleteOrder.trans (le_iInf fun x => (row_le _ _).mpr ((B.mem _ _).mpr (GenF.seed x.property)))
      (CompleteOrder.trans h (iSup_le fun x => (B.into _ _).mpr (GenI.seed x.property)))
  obtain ⟨x,p,q⟩ := incidence _ _ |>.mp c
  obtain ⟨l,a,b⟩ := B.finiteF p
  obtain ⟨m,d,e⟩ := B.finiteI q
  refine ⟨l,m,a,d,B.byColumns ?_⟩
  intro i k f g
  exact ⟨x,b f fun z u => (B.mem _ _).mp (iInf_le (fun v : {z // z ∈ l} => B.eta v.val) ⟨z,u⟩ f g),
    e i fun z u => (B.into _ _).mp (CompleteOrder.trans
      (le_iSup (fun v : {z // z ∈ m} => B.eta v.val) ⟨z,u⟩) k)⟩

variable {B} {n : Nat}
structure Box (u : Fin n → B.Canonical) where
  f : Fin n → B.Filter
  i : Fin n → B.Ideal
  low : ∀ k, B.pol.row (f k) ≤ u k
  high : ∀ k, u k ≤ B.pol.column (i k)
def Box.points {u : Fin n → B.Canonical} (b : Box u) :=
  {x : Fin n → X // ∀ k, (b.f k).has (x k) ∧ (b.i k).has (x k)}
def sigma (op : (Fin n → X) → X) (u : Fin n → B.Canonical) :=
  iSup fun b : Box u => iInf fun x : b.points => B.eta (op x.val)
def piExt (op : (Fin n → X) → X) (u : Fin n → B.Canonical) :=
  iInf fun b : Box u => iSup fun x : b.points => B.eta (op x.val)

theorem compare (op : (Fin n → X) → X) (u : Fin n → B.Canonical) :
    sigma op u ≤ piExt op u := by
  apply iSup_le
  intro a
  apply le_iInf
  intro b
  have h (k : Fin n) : ∃ x, ((a.f k).has x ∧ (a.i k).has x) ∧
      ((b.f k).has x ∧ (b.i k).has x) := by
    obtain ⟨p,r,s⟩ := (incidence _ _).mp (CompleteOrder.trans (a.low k) (b.high k))
    obtain ⟨q,t,v⟩ := (incidence _ _).mp (CompleteOrder.trans (b.low k) (a.high k))
    obtain ⟨w,j,l⟩ := (incidence _ _).mp (CompleteOrder.trans (a.low k) (a.high k))
    obtain ⟨z,d,e⟩ := (incidence _ _).mp (CompleteOrder.trans (b.low k) (b.high k))
    let x := B.join (B.meet p w) (B.meet q z)
    obtain ⟨i₁,i₂⟩ := (B.lub _ _ _).mp (B.refl x)
    obtain ⟨p₁,p₂⟩ := (B.glb _ _ _).mp (B.refl (B.meet p w))
    obtain ⟨q₁,q₂⟩ := (B.glb _ _ _).mp (B.refl (B.meet q z))
    exact ⟨x,⟨(a.f k).up ((a.f k).both r j) i₁,(a.i k).both ((a.i k).down l p₂) ((a.i k).down v q₁)⟩,
      (b.f k).up ((b.f k).both t d) i₂,(b.i k).both ((b.i k).down s p₁) ((b.i k).down e q₂)⟩
  obtain ⟨x,hx⟩ := Classical.skolem.mp h
  exact CompleteOrder.trans (iInf_le (fun t : a.points => B.eta (op t.val)) ⟨x,fun k => (hx k).1⟩)
    (le_iSup (fun t : b.points => B.eta (op t.val)) ⟨x,fun k => (hx k).2⟩)

theorem extends_op (op : (Fin n → X) → X) (x : Fin n → X) :
    sigma op (B.eta ∘ x) = B.eta (op x) ∧ piExt op (B.eta ∘ x) = B.eta (op x) := by
  let b : Box (B.eta ∘ x) :=
    ⟨B.principalF ∘ x,B.principalI ∘ x,fun k => (row_le _ _).mpr ((B.mem _ _).mpr (B.refl _)),
      fun _ => CompleteOrder.refl _⟩
  have e (y : b.points) : y.val = x := funext fun k => B.anti (y.property k).2 (y.property k).1
  have l : B.eta (op x) ≤ sigma op (B.eta ∘ x) := by
    apply CompleteOrder.trans _ (le_iSup (fun a : Box (B.eta ∘ x) =>
      iInf fun y : a.points => B.eta (op y.val)) b)
    apply le_iInf; intro y; rw [e y]; exact CompleteOrder.refl _
  have r : piExt op (B.eta ∘ x) ≤ B.eta (op x) := by
    apply CompleteOrder.trans (iInf_le (fun a : Box (B.eta ∘ x) =>
      iSup fun y : a.points => B.eta (op y.val)) b)
    apply iSup_le; intro y; rw [e y]; exact CompleteOrder.refl _
  exact ⟨antisymm (CompleteOrder.trans (compare _ _) r) l,antisymm r (CompleteOrder.trans l (compare _ _))⟩
end Bounded
end UniversalAlgebra.Horn

namespace UniversalAlgebra.Horn.Bounded
open CompleteOrder
universe u
variable {X : Type u} (B : Bounded X)
theorem dense (a : B.Canonical) :
    (iSup (fun f : {f // a.mem f} => B.inf f.val.has) = a) ∧
    (iInf (fun i : {i // B.pol.upper a.mem i} => B.sup i.val.has) = a) := by
  have c (f : B.Filter) : B.inf f.has = B.pol.row f := (B.closedRow f).symm
  have o (i : B.Ideal) : B.sup i.has = B.pol.column i := (B.openColumn i).symm
  simp only [c,o,Polarity.joinDense,Polarity.meetDense,and_self]
end UniversalAlgebra.Horn.Bounded
