import ZThree.Partial

/-! A language of computations coded in the first uncountable
stage itself. A term can refer to a whole internally countable
set of subterms. The data and tags of each term precede it in the
canonical order, allowing the preceding partial-solution theorem
to replace a separate apparatus for well-founded trees.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [Adequate D] {W : Scope D}
    {a g h e i x y z μ : Obj D} {r : ℕ} {R : Obj D → Obj D → Prop}

structure PartialMap (W : Scope D) (r : ℕ) (R : Obj D → Obj D → Prop) : Prop where
  test : Grade W false r (TwoArgs D) (fun w => R w.1 w.2)
  unique : ∀ ⦃x y z⦄, W.has x → W.has y → W.has z → R x y → R x z → y=z

theorem PartialMap.read (p : PartialMap W r R) {X : Type} {τ : Input D X}
    {x y : X → Obj D} (a : Mark W τ x) (b : Mark W τ y) :
    Grade W false r τ (fun w => R (x w) (y w)) := p.test.comp (Subst.two a b)

namespace Terms
noncomputable section

def tag (D : Basis M) [Adequate D] (i : ℕ) :=
  natObj D (OmegaY.PTO.Sentence.num D.B.ar.raw i)

theorem tag_mem (D : Basis M) [Adequate D] (i : ℕ) : Here (tag D i) := nat_mem _ _

theorem tag_injective (D : Basis M) [Adequate D] : Injective (tag D) := by
  intro i
  induction i with
  | zero =>
    rintro (_|j) e
    · rfl
    exact (D.B.ar.succ_ne _ (nat_inj D e.symm)).elim
  | succ i ih =>
    rintro (_|j) e
    · exact (D.B.ar.succ_ne _ (nat_inj D e)).elim
    exact congrArg Nat.succ (ih (congrArg (natObj D) (D.B.ar.succ_inj (nat_inj D e))))

def PairValue (g z y : Obj D) :=
  ∃ i, before i z ∧ ∃ j, before j z ∧ z=pair i j ∧
    ∃ v, before v g ∧ At g i v ∧ ∃ w, before w g ∧ At g j w ∧ y=pair v w

def Apply (R : Obj D → Obj D → Prop) (g z y : Obj D) :=
  ∃ v, before v g ∧ At g z v ∧ R v y

def Gather (g z y : Obj D) :=
  (∀ i, mem i z → ∃ v, mem v y ∧ At g i v) ∧
  ∀ v, mem v y → ∃ i, mem i z ∧ At g i v

def Action (μ a e : Obj D) (R : Obj D → Obj D → Prop) (g z y : Obj D) : ℕ → Prop
  | 0 => mem z μ ∧ z=y
  | 1 => mem z μ ∧ mem y a ∧ At e z y
  | 2 => PairValue g z y
  | 3 => Apply R g z y
  | _+4 => Gather g z y

def numbers : List ℕ := [0,1,2,3,4]

def Computes (μ a e : Obj D) (R : Obj D → Obj D → Prop) (g i y : Obj D) :=
  ∃ n ∈ numbers, ∃ z, before z i ∧ i=pair (tag D n) z ∧ Action μ a e R g z y n

theorem pair_up (d : Sub g h) (p : PairValue g z y) : PairValue h z y := by
  obtain ⟨i,m,j,n,rfl,v,_,a,w,_,b,rfl⟩ := p
  have c : At h i v := d _ a
  have e : At h j w := d _ b
  exact ⟨i,m,j,n,rfl,_,c.bounds.2,c,_,e.bounds.2,e,rfl⟩

theorem action_up (d : Sub g h) (n : ℕ) (p : Action μ a e R g z y n) :
    Action μ a e R h z y n := by
  rcases n with _|(_|(_|(_|n)))
  · exact p
  · exact p
  · exact pair_up d p
  · obtain ⟨v,_,m,r⟩ := p
    have t : At h z v := d _ m
    exact ⟨v,t.bounds.2,t,r⟩
  obtain ⟨l,k⟩ := p
  exact ⟨fun _ m => (l _ m).imp fun _ h => ⟨h.1,d _ h.2⟩,
    fun _ m => (k _ m).imp fun _ h => ⟨h.1,d _ h.2⟩⟩

theorem compute_up (d : Sub g h) (p : Computes μ a e R g i y) :
    Computes μ a e R h i y := by
  obtain ⟨n,w,z,l,t,q⟩ := p
  exact ⟨n,w,z,l,t,action_up d n q⟩

end
#print axioms compute_up
end Terms
end GapStudy.ThreeSort.Local.Obj
