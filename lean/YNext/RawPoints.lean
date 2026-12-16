import YNext.Tag

/-! Real 030 positions, with exactly the required restrictions
of every owner change available as original ink relations. -/
namespace YNext.Rates
open YNext.Priced
open OneY.PairPTO
open Classical
noncomputable section
variable {r k i j l n m : ℕ}
variable {x y z : Name r 4} {C D E M N : Cluster r 4}
variable {p q : Fee r 4} {S T : Finset (Name r 4)} {f : Name r 4→Name r 4}
open IBLP.WF030
variable {A B F : Role r}
namespace Tag
variable {u v w a b t : Tag r} {x₀ y₀ z₀ : Pos} {g h : Graph}


def wire (d : Tag r × Cluster r 4 × Cluster r 4) (s t : Tag r) :=
  s.Before d.1 ∧ send d.2.1 d.2.2 s=t

def plan (r : ℕ) : Engraving.Plan (Tag r) (Tag r × Cluster r 4 × Cluster r 4) :=
  ⟨Before,wf _,Before.trans,wire⟩

def pt (u : Tag r) := (plan r).pt u

theorem unique (e : u.pt=v.pt) : u=v := (plan r).unique e
theorem prior_iff : u.pt<v.pt ↔ u.Before v := (plan r).lt_iff
theorem lt_iff : x₀<u.pt ↔ ∃ v : Tag r, v.Before u ∧ x₀=v.pt := (plan r).below_iff
theorem before (q : u.Before v) : u.pt<v.pt := prior_iff.mpr q

def rise (C D : Cluster r 4) (z : Pos) : Pos :=
  match Function.partialInv (pt (r:=r)) z with
  | none => z
  | some t => (send C D t).pt

theorem apply_rise (C D : Cluster r 4) (t : Tag r) : rise C D t.pt=(send C D t).pt := by
  have a : Function.Injective (pt (r:=r)) := fun _ _ => unique
  rw [rise,Function.partialInv_left a]

theorem lift_early (a : u.owner.Before C) : rise C D u.pt=u.pt := by
  rw [apply_rise,keep a]

theorem rel (q : C.Before D) (e : u.owner=C) : u.pt<rise C D u.pt := by
  rw [apply_rise,swap e]
  exact before (.inl (by rw [e];exact q))

theorem mono (p : C.Before D) (a : v.owner.Before C ∨ v.owner=C) (l : x₀<v.pt) :
    rise C D x₀<rise C D v.pt := by
  obtain ⟨y,b,rfl⟩ := lt_iff.mp l
  rw [apply_rise,apply_rise]
  exact before (rising p a b)

theorem above (p : C.Before D) {x : Pos} (h : x<u.pt) : x≤rise C D x := by
  obtain ⟨v,a,rfl⟩ := lt_iff.mp h
  rw [apply_rise]
  exact (leave p).imp (congrArg pt) before

theorem compose_rise (p : C.Before D) (a : u.owner=C) (b : x₀<u.pt) :
    rise D E (rise C D x₀)=rise C E x₀ := by
  obtain ⟨v,l,rfl⟩ := lt_iff.mp b
  have w := owner_le l
  rw [a] at w
  rw [apply_rise,apply_rise,apply_rise,compose p w]

theorem graph_eq (u : Tag r) (C D : Cluster r 4) :
    graphOf u.pt (rise C D)=(plan r).drawn (u,C,D) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨h,rfl⟩
    obtain ⟨v,l,rfl⟩ := lt_iff.mp h
    exact ⟨v,_,⟨l,rfl⟩,rfl,(apply_rise _ _ _).symm⟩
  rintro ⟨v,w,⟨l,e⟩,rfl,rfl⟩
  exact ⟨before l,(apply_rise _ _ _).trans (congrArg pt e)⟩

theorem ink (s : Pos.Supports v.pt (graphOf u.pt (rise C D))) :
    Pos.Has v.pt (graphOf u.pt (rise C D)) := by
  rw [graph_eq] at s ⊢
  exact (plan r).has s

theorem recorded (p : C.Before D) (a : u.owner.Before C ∨ u.owner=C) :
    Pos.Has (rise C D u.pt) (graphOf u.pt (rise C D)) := by
  have s : Pos.Supports (rise C D u.pt) (graphOf u.pt (rise C D)) := by
    rintro x y ⟨l,rfl⟩
    have j := mono p a l
    exact ⟨Pos.leLt (above p l) j,j⟩
  rw [apply_rise] at s ⊢
  exact ink s

end Tag

#print axioms Tag.lt_iff
#print axioms Tag.recorded
end
end YNext.Rates
