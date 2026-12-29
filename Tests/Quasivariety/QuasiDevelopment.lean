import UniversalAlgebra.Finite.QuasiSearch
import UniversalAlgebra.Derive.Quasivariety
import UniversalAlgebra.Relative.RCD
import Tests.Quasivariety.Quasi
import Tests.Finite.Finite

namespace Tests.Quasi
open UniversalAlgebra UniversalAlgebra.Quasi UniversalAlgebra.Search UniversalAlgebra.Birkhoff
quasivariety PointRule over Sig with_laws
  [quasi_id 2 assuming [(.app .c Fin.elim0,.app .d Fin.elim0)] conclude (.var 0,.var 1)]

example : PointRule big.alg := by letI := PointRule.check big; decide
example : ¬ PointRule small.alg := by letI := PointRule.check small; decide
example : ℚ PointRule = PointRule := PointRule.axiomatized
example : Derivable PointRule.theory law := (PointRule.complete law).mpr fun _ a => a law (List.mem_singleton.mpr rfl)
#guard @decide _ (PointRule.check big)
#guard !(@decide _ (PointRule.check small))
#guard (masks alphabet [big,small]).length == 4

/- The empty signature. Every nonsingleton set generates all sets. -/
open Tests.Finite
def noneT : Clause emptySig → Prop := fun _ => False
def emptyOps : Enum (Σ n, emptySig n) := ⟨[],by rintro ⟨_,h⟩; cases h⟩
def two := plain 2

theorem all_of_two (U : SubQ noneT) (h : U.members two.alg) (A) : U.members A := by
  apply U.closed
  intro c k
  apply separated (K := U.members) _ k
  intro x y ne
  classical
  let f : A → Fin 2 := fun z => if z = x then 0 else 1
  refine ⟨two.alg,h,⟨f,fun {_} op => nomatch op⟩,?_⟩
  change f x ≠ f y
  simp [f,Ne.symm ne]

theorem two_of_pair (U : SubQ noneT) {A} (h : U.members A) (x y : A) (n : x ≠ y) :
    U.members two.alg := by
  apply U.closed
  intro c k
  apply separated (K := U.members) _ k
  intro i j ne
  let f : Fin 2 → A := fun t => if t = 0 then x else y
  refine ⟨A,h,⟨f,fun {_} op => nomatch op⟩,?_⟩
  change f i ≠ f j
  change (i : Fin 2) ≠ j at ne
  have g : ∀ i j : Fin 2, i ≠ j → f i ≠ f j := by
    intro a b k
    match a,b with
    | ⟨0,_⟩,⟨0,_⟩ => contradiction
    | ⟨0,_⟩,⟨1,_⟩ => exact n
    | ⟨1,_⟩,⟨0,_⟩ => exact Ne.symm n
    | ⟨1,_⟩,⟨1,_⟩ => contradiction
  exact g i j ne

theorem sets_order (U V : SubQ noneT) : U ≤ V ↔ (U.members two.alg → V.members two.alg) := by
  refine ⟨fun h => h _,?_⟩
  intro k A h
  apply V.closed
  intro c l
  apply separated (K := V.members) _ l
  intro x y ne
  exact ⟨A,all_of_two V (k (two_of_pair U h x y ne)) A,Hom.id _,ne⟩

#guard (masks emptyOps [two]).length == 2
#guard (masks emptyOps [plain 0,plain 1,plain 2,plain 3]).length == 2

open CompleteOrder
abbrev three := (plain 3).alg
def splitAt (i : Fin 3) : Rel noneT three :=
  Rel.kernel (B := two.alg)
    ⟨fun x : Fin 3 => if x = i then (1 : Fin 2) else (0 : Fin 2),fun {_} op => nomatch op⟩
    (fun _ t => False.elim t)

theorem cross (i j : Fin 3) (n : i ≠ j) :
    splitAt i ⊓ splitAt j ≤ (⊥ : Rel noneT three) := by
  have eq : ∀ a b x y : Fin 3, a ≠ b →
      (if x = a then (1 : Fin 2) else 0) = (if y = a then 1 else 0) →
      (if x = b then (1 : Fin 2) else 0) = (if y = b then 1 else 0) → x = y := by decide
  intro x y h
  obtain ⟨p,q⟩ := le_meet.mp (refl (splitAt i ⊓ splitAt j))
  exact (Rel.zero (T := noneT) (A := three) (fun _ t => False.elim t)).mpr
    (eq i j x y n (p h) (q h))

theorem sets_not_rcd : ¬ RelativelyCongruenceDistributive noneT := by
  intro h
  let a := splitAt 0
  let b := splitAt 1
  let c := splitAt 2
  have l : b ≤ b ⊔ c := (join_le.mp (refl _)).1
  have r : c ≤ b ⊔ c := (join_le.mp (refl _)).2
  have g : (b ⊔ c).con.r (1 : Fin 3) (2 : Fin 3) :=
    (b ⊔ c).con.iseqv.trans (r (x := (1 : Fin 3)) (y := (0 : Fin 3)) rfl)
      (l (x := (0 : Fin 3)) (y := (2 : Fin 3)) rfl)
  have pair : (a ⊓ (b ⊔ c)).con.r (1 : Fin 3) (2 : Fin 3) := by
    apply (Congruence.inf_iff _).mpr
    rintro ⟨d,t⟩
    rcases t with rfl|rfl
    · exact rfl
    · exact g
  have k : a ⊓ (b ⊔ c) ≤ (⊥ : Rel noneT three) :=
    trans (h three (fun _ t => False.elim t) a b c)
      (join_le.mpr ⟨cross 0 1 (by decide),cross 0 2 (by decide)⟩)
  have bad : (1 : Fin 3) = 2 := (Rel.zero (T := noneT) (A := three)
    (fun _ t => False.elim t)).mp (k pair)
  contradiction

#guard (relatives alphabet [big] big).items.length == 4
#guard (relatives alphabet [big] small).items.length == 1
#guard (relatives alphabet [big,small] big).items.length == 5

/- The full lattice of sets with two distinguished constants is a diamond. -/
def freeT : Clause Sig → Prop := fun _ => False
def first (A : Alg Sig) : A := @Ops.act Sig A A.model.ops 0 .c Fin.elim0
def second (A : Alg Sig) : A := @Ops.act Sig A A.model.ops 0 .d Fin.elim0

def pointedMap {A B : Alg Sig} (f : A → B)
    (l : f (first A) = first B) (r : f (second A) = second B) : Algebra.Hom A B where
  toFun := f
  map_op := by
    intro n op x
    cases op
    · have e : x = Fin.elim0 := funext fun i => nomatch i
      rw [e]
      change f (first A) = @Ops.act Sig B B.model.ops 0 .c (f ∘ Fin.elim0)
      rw [show f ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 from funext fun i => nomatch i]
      exact l
    · have e : x = Fin.elim0 := funext fun i => nomatch i
      rw [e]
      change f (second A) = @Ops.act Sig B B.model.ops 0 .d (f ∘ Fin.elim0)
      rw [show f ∘ (Fin.elim0 : Fin 0 → A) = Fin.elim0 from funext fun i => nomatch i]
      exact r

def distinct := tab (0 : Fin 2) 1
theorem embed {A B : Alg Sig} {U : SubQ freeT} (h : U.members B)
    (f : Algebra.Hom A B) (k : ∀ x y, f x = f y → x = y) : U.members A := by
  apply U.closed
  intro c l
  exact separated (K := U.members) (fun x y ne => ⟨B,h,f,mt (k x y) ne⟩) l

theorem distinct_part {A : Alg Sig} {U : SubQ freeT} (h : U.members A)
    (ne : first A ≠ second A) : U.members distinct.alg := by
  let f : Fin 2 → A := fun i => if i = 0 then first A else second A
  apply embed h (pointedMap (A := distinct.alg) (B := A) f rfl rfl)
  change ∀ x y : Fin 2, f x = f y → x = y
  intro x y
  match x,y with
  | ⟨0,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ => exact fun _ => rfl
  | ⟨0,_⟩,⟨1,_⟩ => exact fun t => False.elim (ne t)
  | ⟨1,_⟩,⟨0,_⟩ => exact fun t => False.elim (ne t.symm)

theorem equal_part {A : Alg Sig} {U : SubQ freeT} (h : U.members A)
    (e : first A = second A) (z : A) (ne : first A ≠ z) : U.members small.alg := by
  let f : Fin 2 → A := fun i => if i = 0 then first A else z
  apply embed h (pointedMap (A := small.alg) (B := A) f rfl e)
  change ∀ x y : Fin 2, f x = f y → x = y
  intro x y
  match x,y with
  | ⟨0,_⟩,⟨0,_⟩ | ⟨1,_⟩,⟨1,_⟩ => exact fun _ => rfl
  | ⟨0,_⟩,⟨1,_⟩ => exact fun t => False.elim (ne t)
  | ⟨1,_⟩,⟨0,_⟩ => exact fun t => False.elim (ne t.symm)

theorem pointed_order (U V : SubQ freeT) : U ≤ V ↔
    (U.members distinct.alg → V.members distinct.alg) ∧
    (U.members small.alg → V.members small.alg) := by
  classical
  refine ⟨fun h => ⟨h _,h _⟩,?_⟩
  intro k A a
  apply V.closed
  intro c l
  apply separated (K := V.members) _ l
  intro x y n
  by_cases e : first A = second A
  · have z : ∃ z : A, first A ≠ z := by
      by_cases t : first A = x
      · exact ⟨y,t.symm ▸ n⟩
      · exact ⟨x,t⟩
    obtain ⟨z,t⟩ := z
    let f := fun w : A => if w = x then (0 : Fin 2) else 1
    let g := fun w : A => if f w = f (first A) then (0 : Fin 2) else 1
    have i : g (first A) = 0 := by simp [g]
    refine ⟨small.alg,k.2 (equal_part a e z t),pointedMap (B := small.alg) g i
      (e ▸ i),?_⟩
    change g x ≠ g y
    by_cases m : first A = x <;> simp [g,f,m,Ne.symm n]
  · let f := fun w : A => if w = first A then (0 : Fin 2) else 1
    have d := k.1 (distinct_part a e)
    by_cases m : x = first A
    · subst x
      exact ⟨distinct.alg,d,pointedMap (B := distinct.alg) f (by simp [f]; rfl)
        (by simp [f,Ne.symm e]; rfl),show f _ ≠ f y by simp [f,Ne.symm n]⟩
    by_cases p : x = second A
    · let g := fun w : A => if w = second A then (1 : Fin 2) else 0
      subst x
      exact ⟨distinct.alg,d,pointedMap (B := distinct.alg) g (by simp [g,e]; rfl)
        (by simp [g]; rfl),show g _ ≠ g y by simp [g,Ne.symm n]⟩
    by_cases q : y = first A
    · subst y
      exact ⟨distinct.alg,d,pointedMap (B := distinct.alg) f (by simp [f]; rfl)
        (by simp [f,Ne.symm e]; rfl),show f x ≠ f _ by simp [f,m]⟩
    let g := fun w : A => if w = first A ∨ w = x then (0 : Fin 2) else 1
    exact ⟨distinct.alg,d,pointedMap (B := distinct.alg) g (by simp [g]; rfl)
      (by simp [g,Ne.symm e,Ne.symm p]; rfl),show g x ≠ g y by simp [g,q,Ne.symm n]⟩

#guard (masks alphabet [distinct,small]).length == 4

def node (a b : Bool) : SubQ freeT :=
  SubQ.span (family ((if a then [distinct] else []) ++ (if b then [small] else [])))
    fun _ _ _ h => False.elim h

theorem node_bits (a b : Bool) :
    ((node a b).members distinct.alg ↔ a = true) ∧
    ((node a b).members small.alg ↔ b = true) := by
  unfold node
  change (ModelsOf (Laws (family _)) distinct.alg ↔ _) ∧
    (ModelsOf (Laws (family _)) small.alg ↔ _)
  rw [← bit_spec alphabet,← bit_spec alphabet]
  cases a <;> cases b <;> decide

theorem diamond (U : SubQ freeT) : ∃ p : Bool × Bool, node p.1 p.2 = U ∧ ∀ q : Bool × Bool, node q.1 q.2 = U → q = p := by
  classical
  let a := decide (U.members distinct.alg)
  let b := decide (U.members small.alg)
  have x : (node a b).members distinct.alg ↔ U.members distinct.alg :=
    (node_bits a b).1.trans decide_eq_true_iff
  have y : (node a b).members small.alg ↔ U.members small.alg :=
    (node_bits a b).2.trans decide_eq_true_iff
  refine ⟨(a,b),antisymm ((pointed_order _ _).mpr ⟨x.mp,y.mp⟩)
    ((pointed_order _ _).mpr ⟨x.mpr,y.mpr⟩),?_⟩
  rintro ⟨i,j⟩ h
  have e := node_bits i j
  change node i j = U at h
  rw [h] at e
  exact Prod.ext (Bool.eq_iff_iff.mpr (e.1.symm.trans decide_eq_true_iff.symm))
    (Bool.eq_iff_iff.mpr (e.2.symm.trans decide_eq_true_iff.symm))
end Tests.Quasi
