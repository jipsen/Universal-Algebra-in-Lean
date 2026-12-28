import UniversalAlgebra.Congruence.CongruenceLattice

/-! Mal'cev chains. A unary polynomial may use the variable repeatedly
and arbitrary parameters from the algebra. -/
namespace UniversalAlgebra.Congruence
universe s u
variable {S : Nat → Type s} {T : Theory S} {A : Type u} {a : Model T A}

inductive Poly (a : Model T A) : (A → A) → Prop where
  | var : Poly a id
  | param (b : A) : Poly a (fun _ => b)
  | op {n} (f : S n) (p : Fin n → A → A) (h : ∀ i, Poly a (p i)) :
      Poly a (fun x => @Ops.act S A a.ops n f (fun i => p i x))

theorem Poly.comp {p q : A → A} (h : Poly a p) (k : Poly a q) : Poly a (p ∘ q) := by
  induction h with
  | var => exact k
  | param b => exact .param b
  | op f p _ ih => exact .op f (fun i => p i ∘ q) ih

theorem Poly.respects {p : A → A} (h : Poly a p) (d : Congruence a) {x y} (e : d.r x y) :
    d.r (p x) (p y) := by
  induction h with
  | var => exact e
  | param b => exact d.iseqv.refl b
  | op f p _ ih => exact d.compatible f _ _ ih

inductive Zigzag (a : Model T A) (R : A → A → Prop) : A → A → Prop where
  | refl (x) : Zigzag a R x x
  | link {x y p} (h : R x y) (k : Poly a p) : Zigzag a R (p x) (p y)
  | symm {x y} : Zigzag a R x y → Zigzag a R y x
  | trans {x y z} : Zigzag a R x y → Zigzag a R y z → Zigzag a R x z

variable {R : A → A → Prop}
theorem Zigzag.map {x y p} (e : Zigzag a R x y) (k : Poly a p) :
    Zigzag a R (p x) (p y) := by
  induction e with
  | refl => exact .refl _
  | @link x y q h g => exact Zigzag.link (x := x) (y := y) (p := p ∘ q) h (k.comp g)
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

private theorem vary {n} (g : (Fin n → A) → A)
    (hg : ∀ p : Fin n → A → A, (∀ i, Poly a (p i)) → Poly a (fun x => g (fun i => p i x)))
    (x y : Fin n → A) (e : ∀ i, Zigzag a R (x i) (y i)) :
    Zigzag a R (g x) (g y) := by
  induction n with
  | zero =>
    have h : x = y := funext fun i => nomatch i
    rw [h]; exact .refl _
  | succ n ih =>
    let tail := fun i : Fin n => x i.succ
    have poly : Poly a (fun b => g (Fin.cases b tail)) := by
      let p : Fin (n+1) → A → A := Fin.cases id (fun i _ => tail i)
      have k : ∀ i, Poly a (p i) := by
        intro i
        cases i using Fin.cases with
        | zero => exact .var
        | succ j => exact .param _
      have eq : (fun b => g (Fin.cases b tail)) = (fun b => g (fun i => p i b)) := by
        funext b
        apply congrArg g
        funext i
        cases i using Fin.cases <;> rfl
      exact eq.symm ▸ hg p k
    have eta (z : Fin (n+1) → A) : Fin.cases (z 0) (fun i => z i.succ) = z := by
      funext i
      cases i using Fin.cases <;> rfl
    have first := (e 0).map poly
    change Zigzag a R (g (Fin.cases (x 0) (fun i => x i.succ))) _ at first
    rw [eta] at first
    refine first.trans ?_
    let G := fun z : Fin n → A => g (Fin.cases (y 0) z)
    have hG : ∀ p : Fin n → A → A, (∀ i, Poly a (p i)) → Poly a (fun b => G (fun i => p i b)) := by
      intro p k
      let q : Fin (n+1) → A → A := Fin.cases (fun _ => y 0) p
      have eq : (fun b => G (fun i => p i b)) = (fun b => g (fun i => q i b)) := by
        funext b
        apply congrArg g
        funext i
        cases i using Fin.cases <;> rfl
      rw [eq]
      apply hg
      intro i
      cases i using Fin.cases with
      | zero => exact .param _
      | succ j => exact k j
    have last := ih G hG tail (fun i => y i.succ) (fun i => e i.succ)
    unfold G at last
    rwa [eta] at last

def chainCon (a : Model T A) (R : A → A → Prop) : Congruence a where
  r := Zigzag a R
  iseqv := ⟨Zigzag.refl,Zigzag.symm,Zigzag.trans⟩
  compatible f x y e := vary _ (Poly.op f) x y e

theorem malcev (a : Model T A) (R : A → A → Prop) (x y : A) :
    (generated a R).r x y ↔ Zigzag a R x y := by
  constructor
  · exact fun h => h (chainCon a R) (fun ⦃_ _⦄ e => .link e .var)
  · intro h
    induction h with
    | refl => exact (generated a R).iseqv.refl _
    | link e k => exact k.respects _ (subset_generated a R e)
    | symm _ ih => exact (generated a R).iseqv.symm ih
    | trans _ _ ih jh => exact (generated a R).iseqv.trans ih jh
end UniversalAlgebra.Congruence
