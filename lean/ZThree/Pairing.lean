import ZThree.Comprehension

/-!
Membership codes for pairs of reals and for binary predicates. All
number pairing is the relation interpreted by the same (possibly
nonstandard) model. Arbitrary family parameters are allowed.
-/
namespace GapStudy.ThreeSort.Local
open OmegaY.PTO.Gap
open OmegaY.PTO.Gap.SetTree (Term pair_inj)
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second Function Arithmetic
variable {M : Model} {X Y Z : Type}
    {Γ : Local.Ctx M X} {Δ : Local.Ctx M Y} {π : Y → X}
    {i j n : X → M.N} {r s t : X → M.R} {u v : X → M.F}

structure Ground (M : Model) where
  ar : SetTree.Arithmetic M.pred (Reals M)
  low : LowCA M

theorem ground (m : Numeric M) {d : ℕ} (t : LevelCA M d) : Nonempty (Ground M) := by
  obtain ⟨A⟩ := Inner.lift_old m t
  exact ⟨⟨A,t.low⟩⟩

namespace Ground
variable (B : Ground M)
abbrev zero := B.ar.raw.zero
abbrev succ := B.ar.raw.S
abbrev pack := B.ar.raw.pair
abbrev one := B.succ B.zero

theorem pack_def (a : Term Γ.num i) (b : Term Γ.num j) (c : Term Γ.num n) :
    Simple Γ (fun x => B.pack (i x) (j x) = n x) :=
  Simple.of_old (SetTree.Def.pair B.ar a b c)

theorem succ_def (a : Term Γ.num i) (b : Term Γ.num j) :
    Simple Γ (fun x => B.succ (i x) = j x) :=
  Simple.of_old (SetTree.Def.succ B.ar a b)

theorem bits (a : Term Γ.real r) (b : Term Γ.num i) (c : Term Γ.num j) :
    Simple Γ (fun x => M.lower (B.pack (i x) (j x)) (r x)) := by
  have v : Simple Γ (fun x => ∃ z, B.pack (i x) (j x) = z ∧ M.lower z (r x)) := by
    refine Local.exN ?_
    intro Y Δ π l t h
    exact (B.pack_def (l.num b) (l.num c) h).and (Simple.mem h (l.real a))
  exact v.congr fun _ => by simp

def combine (x y : M.R) (z : M.N) :=
  (∃ n, B.pack B.zero n = z ∧ M.lower n x) ∨ (∃ n, B.pack B.one n = z ∧ M.lower n y)

theorem combine_def (a : Term Γ.real r) (b : Term Γ.real s) (c : Term Γ.num n) :
    Simple Γ (fun x => B.combine (r x) (s x) (n x)) := by
  apply Simple.or
  · refine Local.exN ?_
    intro Y Δ π l w h
    exact (B.pack_def (Term.const _) h (l.num c)).and (Simple.mem h (l.real a))
  refine Local.exN ?_
  intro Y Δ π l w h
  exact (B.pack_def (Term.const _) h (l.num c)).and (Simple.mem h (l.real b))

theorem pair_exists (x y : M.R) : ∃ z, ∀ i, M.lower i z ↔ B.combine x y i :=
  Simple.realizeN B.low (B.combine_def (Term.const x) (Term.const y) (numId M))

noncomputable def pair (x y : M.R) : M.R := (B.pair_exists x y).choose

theorem read (x y : M.R) (i : M.N) :
    M.lower i (B.pair x y) ↔ B.combine x y i := (B.pair_exists x y).choose_spec _

theorem left (x y : M.R) (i : M.N) :
    M.lower (B.pack B.zero i) (B.pair x y) ↔ M.lower i x := by
  rw [B.read]
  constructor
  · rintro (⟨a,e,h⟩|⟨a,e,_⟩)
    · exact (pair_inj B.ar e).2 ▸ h
    exact (B.ar.succ_ne _ (pair_inj B.ar e).1).elim
  exact fun h => .inl ⟨i,rfl,h⟩

theorem right (x y : M.R) (i : M.N) :
    M.lower (B.pack B.one i) (B.pair x y) ↔ M.lower i y := by
  rw [B.read]
  constructor
  · rintro (⟨a,e,_⟩|⟨a,e,h⟩)
    · exact (B.ar.succ_ne _ (pair_inj B.ar e).1.symm).elim
    exact (pair_inj B.ar e).2 ▸ h
  exact fun h => .inr ⟨i,rfl,h⟩

theorem pair_eq {x y z w : M.R} (e : B.pair x y = B.pair z w) : x=z ∧ y=w :=
  ⟨M.real_ext fun i => by rw [← B.left x y,← B.left z w,e],
   M.real_ext fun i => by rw [← B.right x y,← B.right z w,e]⟩

theorem pair_def (a : Term Γ.real r) (b : Term Γ.real s) (c : Term Γ.real t) :
    Simple Γ (fun x => B.pair (r x) (s x) = t x) := by
  refine (Local.allN (R:=fun x i => B.combine (r x) (s x) i ↔ M.lower i (t x)) ?_).congr ?_
  · intro Y Δ π l n h
    exact (B.combine_def (l.real a) (l.real b) h).iff (Simple.mem h (l.real c))
  intro x
  exact ⟨fun h => M.real_ext fun i => (B.read _ _ i).trans (h i),
    fun e i => by rw [←e]; exact (B.read _ _ i).symm⟩

def edge (F : M.F) (x y : M.R) := M.upper (B.pair x y) F

theorem edge_def (f : Term Γ.fam u) (a : Term Γ.real r) (b : Term Γ.real s) :
    Simple Γ (fun x => B.edge (u x) (r x) (s x)) := by
  have q : Simple Γ (fun x => ∃ z, B.pair (r x) (s x) = z ∧ M.upper z (u x)) := by
    refine Local.exR ?_
    intro Y Δ π l w h
    exact (B.pair_def (l.real a) (l.real b) h).and (Simple.elem h (l.fam f))
  exact q.congr fun _ => by simp [edge]

end Ground

#print axioms ground
#print axioms Ground.pair_eq
#print axioms Ground.edge_def
end GapStudy.ThreeSort.Local
