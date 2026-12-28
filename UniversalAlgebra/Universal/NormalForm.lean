import UniversalAlgebra.Universal.Basic

/-! A finite clausal normal form without equality tests on symbols.
A signed list records a partial valuation by its true and false atoms.
Compilation collects the ways in which a formula can fail. -/
namespace UniversalAlgebra.Horn.UC.QF
variable {L : Signature} {n : Nat}

abbrev Pattern (L : Signature) (n : Nat) := List (Atom L n) × List (Atom L n)
def matchesAt (A : Obj L) (ρ : Fin n → A) (p : Pattern L n) :=
  (∀ a ∈ p.1, Sat A ρ a) ∧ (∀ a ∈ p.2, ¬ Sat A ρ a)

def combine (ps qs : List (Pattern L n)) :=
  ps.flatMap fun p => qs.map fun q => (p.1 ++ q.1,p.2 ++ q.2)

def patterns : QF L n → Bool → List (Pattern L n)
  | .atom a, true => [([a],[])]
  | .atom a, false => [([],[a])]
  | .bot, true => []
  | .bot, false => [([],[])]
  | .imp p q, true => patterns p false ++ patterns q true
  | .imp p q, false => combine (patterns p true) (patterns q false)

variable (A : Obj L) (ρ : Fin n → A)
def realizes (ps : List (Pattern L n)) := ∃ p ∈ ps, matchesAt A ρ p

theorem append (ps qs : List (Pattern L n)) :
    realizes A ρ (ps ++ qs) ↔ realizes A ρ ps ∨ realizes A ρ qs := by
  simp only [realizes,List.mem_append,or_and_right,exists_or]

theorem both (ps qs : List (Pattern L n)) :
    realizes A ρ (combine ps qs) ↔ realizes A ρ ps ∧ realizes A ρ qs := by
  constructor
  · rintro ⟨w,t,h,g⟩
    obtain ⟨p,i,j⟩ := List.mem_flatMap.mp t
    obtain ⟨q,k,rfl⟩ := List.mem_map.mp j
    exact ⟨⟨p,i,fun a e => h a (List.mem_append_left _ e),fun a e => g a (List.mem_append_left _ e)⟩,
      ⟨q,k,fun a e => h a (List.mem_append_right _ e),fun a e => g a (List.mem_append_right _ e)⟩⟩
  · rintro ⟨⟨p,i,h,g⟩,⟨q,k,b,d⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨p,i,List.mem_map.mpr ⟨q,k,rfl⟩⟩,
      fun a e => (List.mem_append.mp e).elim (h a) (b a),
      fun a e => (List.mem_append.mp e).elim (g a) (d a)⟩

theorem correct (p : QF L n) :
    (realizes A ρ (patterns p true) ↔ p.eval A ρ) ∧
    (realizes A ρ (patterns p false) ↔ ¬ p.eval A ρ) := by
  classical
  induction p with
  | atom a => simp [patterns,realizes,matchesAt,eval]
  | bot => simp [patterns,realizes,matchesAt,eval]
  | imp p q i j =>
    simp only [patterns,append,both,i.1,i.2,j.1,j.2,eval]
    by_cases h : p.eval A ρ <;> simp [h]

def clauses (p : QF L n) : List (UniversalClause L) :=
  (patterns p false).map fun w => ⟨n,w.1,w.2⟩

theorem clauses_correct (p : QF L n) :
    Models (fun c => c ∈ clauses p) A ↔ ∀ σ, p.eval A σ := by
  classical
  constructor
  · intro h σ
    apply Classical.byContradiction
    intro z
    obtain ⟨w,k,m,g⟩ := (correct A σ p).2.mpr z
    obtain ⟨a,t,e⟩ := h _ (List.mem_map.mpr ⟨w,k,rfl⟩) σ m
    exact g a t e
  · intro h c t
    obtain ⟨w,k,rfl⟩ := List.mem_map.mp t
    intro σ m
    apply Classical.byContradiction
    intro z
    exact (correct A σ p).2.mp ⟨w,k,m,fun a e g => z ⟨a,e,g⟩⟩ (h σ)
end UniversalAlgebra.Horn.UC.QF
