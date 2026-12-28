import UniversalAlgebra.Logic.Consequence

/-!
# Compactness of equational consequence

Any derivable identity uses only finitely many of the given axioms.
A list suffices to witness finite support, even when equality of terms
is undecidable. The proof combines finitely many witnesses at each
congruence step by induction on the arity of its operation symbol.
-/

namespace UniversalAlgebra
universe s u
variable {S : Nat → Type s} {T : Theory S} {X : Type u} {p q : TermOn S X}

/-- An equation together with evidence that it belongs to the theory. -/
structure Theory.Axiom (T : Theory S) where
  arity : Nat
  lhs : Term S arity
  rhs : Term S arity
  proof : T arity lhs rhs

/-- The finite subtheory consisting of the displayed axioms. -/
def Theory.fromList (T : Theory S) (L : List (Axiom T)) : Theory S :=
  fun n l r => ∃ h : T n l r, (⟨n, l, r, h⟩ : Axiom T) ∈ L

theorem Theory.fromList_le (T : Theory S) (L : List (Axiom T)) ⦃n l r⦄
    (d : T.fromList L n l r) : T n l r := d.elim (fun h _ => h)

private theorem weakenSupport {L M : List (Theory.Axiom T)} (h : L ⊆ M)
    (d : Derives (T.fromList L) p q) : Derives (T.fromList M) p q :=
  d.mono (fun ⦃_ _ _⦄ e => e.imp (fun _ he => h he))

-- Combine the supports of all argument proofs without using any choice axiom.
private theorem combineSupports {n : Nat} (l r : Fin n → TermOn S X)
    (h : ∀ i, ∃ L, Derives (T.fromList L) (l i) (r i)) :
    ∃ L, ∀ i, Derives (T.fromList L) (l i) (r i) := by
  induction n with
  | zero => exact ⟨[], fun i => nomatch i⟩
  | succ n ih =>
    obtain ⟨L, head⟩ := h 0
    obtain ⟨M, tail⟩ := ih (fun i => l i.succ) (fun i => r i.succ) (fun i => h i.succ)
    refine ⟨L ++ M, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact weakenSupport (List.subset_append_left L M) head
    | succ j => exact weakenSupport (List.subset_append_right L M) (tail j)

/-- Every derivation can be reproduced from a finite subtheory. -/
theorem Derives.finite_support (d : Derives T p q) : ∃ L, Derives (T.fromList L) p q := by
  induction d with
  | axiom_ e σ =>
    exact ⟨[⟨_, _, _, e⟩], .axiom_ ⟨e, List.mem_cons.mpr (.inl rfl)⟩ σ⟩
  | refl => exact ⟨[], .refl _⟩
  | symm _ ih =>
    obtain ⟨L, d⟩ := ih
    exact ⟨L, d.symm⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨L, a⟩ := ih₁
    obtain ⟨M, b⟩ := ih₂
    exact ⟨L ++ M, (weakenSupport (List.subset_append_left L M) a).trans
      (weakenSupport (List.subset_append_right L M) b)⟩
  | congr f _ ih =>
    obtain ⟨L, proofs⟩ := combineSupports _ _ ih
    exact ⟨L, .congr f proofs⟩

/-- Semantic compactness follows from completeness and finite proof support. -/
theorem Entails.compact (h : Entails T p q) : ∃ L, Entails (T.fromList L) p q := by
  obtain ⟨L, d⟩ := h.complete.finite_support
  exact ⟨L, d.entails⟩

theorem entails_iff_finite : Entails T p q ↔ ∃ L, Entails (T.fromList L) p q := by
  refine ⟨Entails.compact, ?_⟩
  rintro ⟨L, h⟩
  exact (h.complete.mono (T.fromList_le L)).entails

theorem Theory.closure_finite {n : Nat} {l r : Term S n} :
    T.closure n l r ↔ ∃ L, (T.fromList L).closure n l r := by
  constructor
  · exact Derives.finite_support
  · rintro ⟨L, d⟩
    exact Theory.monotone (T.fromList_le L) d

end UniversalAlgebra
