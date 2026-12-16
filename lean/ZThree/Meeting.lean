import ZThree.Schedule

/-!
The meeting condition is the union of the successive conditions
inside the hull. Its length has no extra positions: every position
in the domain came from a condition in the hull.
-/
namespace GapStudy.ThreeSort.Local.Obj
open Space Function
variable {M : Model} {D : Basis M} [OrderedBasis D] {W : Scope D}
    {A K S : Space D} {P p t a : Obj D} {R H : Obj D → Obj D → Prop}

def NoExtra (P t p : Obj D) :=
  ∀ i, mem i (domain p) → ∃ q, mem q t ∧ mem q P ∧ mem i (domain q)

theorem Forcing.meet (d : Forcing W K P) (s : LocalRelation W R) (v : Provides P R t)
    (w : W.has t) (m : Countable W t) (h : mem p t) (k : mem p P) :
    ∃ q, mem q P ∧ Sub p q ∧ NoExtra P t q ∧ HitIn P R t q := by
  have n := d.data.numbers
  have u := d.data.schemas
  have z := u.rules 0 (Nat.zero_le _)
  obtain ⟨g,l,e⟩ := m
  obtain ⟨f,b,i,r⟩ := (schedule n s d.has w l).iterate n (d.owned k) u
  have step (j) := (r j).persists
  have a : ∀ j, mem (f (natObj D j)) t :=
    b.induct n z ((Plain.mem (Mark.id W) (Mark.const w)).grade false 0)
      (by rw [i];exact h) (fun _ => (step _).2.1)
  have c : ∀ j, mem (f (natObj D j)) P :=
    b.induct n z ((Plain.mem (Mark.id W) (Mark.const d.has)).grade false 0)
      (by rw [i];exact k) (fun _ => (step _).2.2)
  obtain ⟨y,q,x⟩ := b.range n.omega
  have get (v) (u : mem v y) : ∃ j, f (natObj D j)=v := by
    obtain ⟨j,l,rfl⟩ := (x _).mp u
    obtain ⟨j,rfl⟩ := (numbers _).mp l
    exact ⟨j,rfl⟩
  have t' : Sub y t := by
    intro v u
    obtain ⟨j,rfl⟩ := get _ u
    exact a j
  have p' : Sub y P := by
    intro v u
    obtain ⟨j,rfl⟩ := get _ u
    exact c j
  have mono := b.mono n (fun _ => (step _).1)
  have comp : Compatible y := by
    intro v r w l
    obtain ⟨j,hj,rfl⟩ := (x _).mp r
    obtain ⟨i,hi,rfl⟩ := (x _).mp l
    have o := ordinal_ord (counts D)
    rcases comparable (member_ord o hj) (member_ord o hi) with d|rfl|d
    · exact .inl (mono i hi j d)
    · exact .inl (.refl _)
    exact .inr (mono j hj i d)
  have count := b.range_covered x n.omega n.omega q (Covers.refl n.omega)
  refine ⟨_,d.fusion q count p' comp,subset_of_union ((x _).mpr ⟨_,nat_mem _ _,i⟩),?_,?_⟩
  · intro j f
    obtain ⟨v,u,l⟩ := (domain_union _ _).mp f
    exact ⟨v,t' _ u,p' _ u,l⟩
  intro j v'
  obtain ⟨u,m,g⟩ := e.1 _ v'
  obtain ⟨j,rfl⟩ := (numbers _).mp m
  have w := (r j).satisfies v e (nat_mem _ _) v' g (a j) (c j)
  exact ⟨_,a _,c _,subset_of_union ((x _).mpr ⟨_,nat_mem _ _,rfl⟩),w⟩

theorem Forcing.realize (d : Forcing W K P) (u : W.has (ordinal A))
    (l : High W K (ordinal A)) (e : Achievable W (level A) (omegaObj D) P H)
    (w : W.has a) (m : Sub a (level A)) (b : Countable W a) (k : mem p P) (h : mem p a) :
    ∃ S t f q, Condensed W A S t f ∧ Sub a t ∧ Countable W t ∧
      mem (ordinal S) (ordinal K) ∧ mem q P ∧ Sub p q ∧ NoExtra P t q ∧ H t q := by
  have n := d.data.numbers
  obtain ⟨y,j,_⟩ := (high_iff u).mp l
  have v : Sub P (level A) := fun _ h =>
    (mem_level _ _).mpr (((mem_level _ _).mp (d.small _ h)).up j.1)
  have s := stage_setting d.data.schemas n y (Scope.lower_level u) n.reservoir
  obtain ⟨R,r,o,g⟩ := e
  have z := provides_demand s d.has v o r
  obtain ⟨S,t,f,C,i,c,ord,_,a',s'⟩ := condense s w m b (g.and s z)
  obtain ⟨q,k,l',u,v⟩ := d.meet r s' C.dom c (i _ h) k
  exact ⟨S,t,f,q,C,i,c,(d.data.toWorking.member_iff (ordinal_ord _)).mpr ord,
    k,l',u,a' _ k v⟩

#print axioms Forcing.meet
#print axioms Forcing.realize
end GapStudy.ThreeSort.Local.Obj
