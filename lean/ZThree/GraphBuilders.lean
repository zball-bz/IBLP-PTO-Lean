import ZThree.GenericQuery

/-! Absolute graph operations. A domain or range truncation is
taken in the ambient order and composition is literal relational
composition, including the undefined part of either operand. -/
namespace GapStudy.ThreeSort.Local.Obj.Branch
open Space Function
noncomputable section
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {S : Space D} {a b c g h k u x y z : Obj D} {R : Obj D → Obj D → Prop}

def lowerSet (x : Obj D) := (pred_exists (x:=x) (W:=Scope.all) trivial).choose

theorem lower_iff (z x : Obj D) : mem z (lowerSet x) ↔ before z x :=
  (pred_exists (x:=x) (W:=Scope.all) trivial).choose_spec.2 _

theorem lower_owned (p : W.has x) : W.has (lowerSet x) := by
  obtain ⟨y,q,t⟩ := pred_exists p
  exact t.unique (fun _ => lower_iff _ _) ▸ q

theorem lower_ordinal (S : Space D) : lowerSet (ordinal S)=level S :=
  extensional fun _ => (lower_iff _ _).trans (level_order _ _).symm

def Bare (g : Obj D) := ∀ z, mem z g → ∃ x y, z=pair x y

theorem Bare.sub (m : Bare g) (t : ∀ x y, At g x y → At h x y) : Sub g h := by
  intro z u
  obtain ⟨x,y,rfl⟩ := m _ u
  exact t _ _ u

theorem Bare.eq (m : Bare g) (n : Bare h) (t : ∀ x y, At g x y ↔ At h x y) : g=h :=
  extensional fun _ => ⟨m.sub (fun _ _ => (t _ _).mp) _,
    n.sub (fun _ _ => (t _ _).mpr) _⟩

def exactGraph (R : Obj D → Obj D → Prop) (g : Obj D) :=
  Bare g ∧ ∀ x y, At g x y ↔ R x y

theorem exactGraph.unique (s : exactGraph R g) (t : exactGraph R h) : g=h :=
  s.1.eq t.1 fun _ _ => (s.2 _ _).trans (t.2 _ _).symm

theorem builds (u : W.has a) (v : W.has b) (d : Link W R)
    (e : ∀ ⦃x y⦄, R x y → before x a ∧ before y b) :
    ∃ g, W.has g ∧ exactGraph R g := by
  obtain ⟨g,w,k⟩ := d.slice (lower_owned u) (lower_owned v)
  refine ⟨g,w,?_,?_⟩
  · intro z m
    obtain ⟨x,_,y,_,r,_⟩ := (k z).mp m
    exact ⟨x,y,r⟩
  intro x y
  refine (k _).trans ⟨?_,fun m =>
    ⟨x,(lower_iff _ _).mpr (e m).1,y,(lower_iff _ _).mpr (e m).2,rfl,m⟩⟩
  rintro ⟨_,_,_,_,q,m⟩
  obtain ⟨rfl,rfl⟩ := pair_injective q
  exact m

theorem firstBuild (p : W.has g) (q : W.has a) :
    ∃ h, W.has h ∧ exactGraph (fun x y => before x a ∧ At g x y) h :=
  builds p p (fun x y => (x.before (Mark.const q)).and ((Mark.const p).entry x y))
    fun _ _ h => h.2.bounds

theorem lastBuild (p : W.has g) (q : W.has a) :
    ∃ h, W.has h ∧ exactGraph (fun x y => before y a ∧ At g x y) h :=
  builds p p (fun x y => (y.before (Mark.const q)).and ((Mark.const p).entry x y))
    fun _ _ h => h.2.bounds

theorem joinBuild (p : W.has g) (q : W.has h) :
    ∃ k, W.has k ∧ exactGraph (fun x y => ∃ u, At g x u ∧ At h u y) k := by
  refine builds p q ?_ (fun _ _ ⟨_,r,t⟩ => ⟨r.bounds.1,t.bounds.2⟩)
  intro X τ x y s t
  refine (exEarlier (P:=fun u z => At g (x u) z ∧ At h z (y u)) (Mark.const p) ?_).congr ?_
  · intro Y υ π m z r
    exact ((Mark.const p).entry (m.mark s) r).and ((Mark.const q).entry r (m.mark t))
  exact fun _ => exists_congr fun _ => and_iff_right_of_imp fun v => v.1.bounds.2

def trim (a g : Obj D) := (firstBuild (g:=g) (a:=a) (W:=Scope.all) trivial trivial).choose
def prune (a g : Obj D) := (lastBuild (g:=g) (a:=a) (W:=Scope.all) trivial trivial).choose
def chain (g h : Obj D) := (joinBuild (g:=g) (h:=h) (W:=Scope.all) trivial trivial).choose

theorem trimmed (a g : Obj D) : exactGraph (fun x y => before x a ∧ At g x y) (trim a g) :=
  (firstBuild (g:=g) (a:=a) (W:=Scope.all) trivial trivial).choose_spec.2
theorem pruned (a g : Obj D) : exactGraph (fun x y => before y a ∧ At g x y) (prune a g) :=
  (lastBuild (g:=g) (a:=a) (W:=Scope.all) trivial trivial).choose_spec.2
theorem chained (g h : Obj D) : exactGraph (fun x y => ∃ u, At g x u ∧ At h u y) (chain g h) :=
  (joinBuild (g:=g) (h:=h) (W:=Scope.all) trivial trivial).choose_spec.2

theorem trim_mem (t : W.has a) (u : W.has g) : W.has (trim a g) := by
  obtain ⟨h,w,m⟩ := firstBuild u t
  exact m.unique (trimmed _ _) ▸ w
theorem prune_mem (t : W.has a) (u : W.has g) : W.has (prune a g) := by
  obtain ⟨h,w,m⟩ := lastBuild u t
  exact m.unique (pruned _ _) ▸ w
theorem chain_mem (t : W.has g) (u : W.has h) : W.has (chain g h) := by
  obtain ⟨h,w,m⟩ := joinBuild t u
  exact m.unique (chained _ _) ▸ w

theorem at_trim : At (trim a g) x y ↔ before x a ∧ At g x y := (trimmed _ _).2 _ _
theorem at_prune : At (prune a g) x y ↔ before y a ∧ At g x y := (pruned _ _).2 _ _
theorem at_chain : At (chain g h) x y ↔ ∃ u, At g x u ∧ At h u y := (chained _ _).2 _ _

end
#print axioms trim_mem
#print axioms chain_mem
end GapStudy.ThreeSort.Local.Obj.Branch
