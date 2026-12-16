import PanelA.Compile

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! An outgoing hot link at b has destination rho(b). The nonempty
finite relay is recorded backwards, from b down to the link entering
at y. Only an internal integer is quantified for the list. -/
variable {A : World} {s b i j r y : A.N}

def Active (A : World) (s r b : A.N) := on A s b ∧ hot A s b ∧ r≤rho A s b
def Runs (A : World) (s r y b l n : A.N) :=
  nth A l 0=b ∧ e A s (nth A l n)=y ∧
  (∀ i, i≤n → Active A s r (nth A l i)) ∧
  (∀ i, i<n → p A s (nth A l i)=nth A l (A.raw.S i))

def Ray (A : World) (s r y b : A.N) := ∃ l n, Runs A s r y b l n
def closed (A : World) (s y b : A.N) := Ray A s y y b
def edge (A : World) (s i j : A.N) := on A s i ∧ on A s j ∧ i<j ∧ q A s j=i

theorem Active_def {Γ : Context} {s r b : Value Γ} (a : Term Γ s)
    (c : Term Γ r) (d : Term Γ b) : Def Γ (fun A w => Active A (s A w) (r A w) (b A w)) :=
  (on_def a d).and ((hot_def a d).and (le_def c (rho_def a d)))

theorem edge_def {Γ : Context} {s i j : Value Γ} (a : Term Γ s)
    (c : Term Γ i) (d : Term Γ j) : Def Γ (fun A w => edge A (s A w) (i A w) (j A w)) :=
  (on_def a c).and ((on_def a d).and ((lt_def c d).and ((q_def a d).eq c)))

theorem Ray_def {Γ : Context} {s r y b : Value Γ} (a : Term Γ s) (c : Term Γ r)
    (d : Term Γ y) (h : Term Γ b) :
    Def Γ (fun A w => Ray A (s A w) (r A w) (y A w) (b A w)) := by
  unfold Ray Runs Active
  route_form

theorem closed_def {Γ : Context} {s y b : Value Γ} (a : Term Γ s)
    (d : Term Γ y) (h : Term Γ b) : Def Γ (fun A w => closed A (s A w) (y A w) (b A w)) :=
  Ray_def a d d h

theorem Ray.one (a : on A s b) (c : hot A s b) (d : r≤rho A s b) (u : e A s b=y) :
    Ray A s r y b := by
  refine ⟨cons A (nil A) b,0,nth_head ..,by rw [nth_head,u],?_,?_⟩
  · intro i t
    rw [le_antisymm t (zero_bound _ _),nth_head]
    exact ⟨a,c,d⟩
  exact fun _ x => ((zero_bound _ _).not_gt x).elim

theorem Ray.more (a : on A s b) (c : hot A s b) (d : r≤rho A s b)
    (u : Ray A s r y (p A s b)) : Ray A s r y b := by
  obtain ⟨l,n,t,z,g,k⟩ := u
  refine ⟨cons A l b,A.raw.S n,nth_head ..,by rw [nth_cons];exact z,?_,?_⟩
  · intro i h
    rcases zero_or_next i with rfl|⟨i,rfl⟩
    · rw [nth_head];exact ⟨a,c,d⟩
    rw [nth_cons]
    exact g _ ((lt_next ..).mp ((next_le ..).mp h))
  intro i h
  rcases zero_or_next i with rfl|⟨i,rfl⟩
  · rw [nth_head,nth_cons];exact t.symm
  rw [nth_cons,nth_cons]
  exact k _ ((next_le ..).mp ((lt_next ..).mp h))

theorem ray_iff :
    Ray A s r y b ↔ on A s b ∧ hot A s b ∧ r≤rho A s b ∧
      (e A s b=y ∨ Ray A s r y (p A s b)) := by
  constructor
  · rintro ⟨l,n,t,z,g,k⟩
    have a := g _ (zero_bound _ _)
    rw [t] at a
    refine ⟨a.1,a.2.1,a.2.2,?_⟩
    rcases zero_or_next n with rfl|⟨n,rfl⟩
    · rw [t] at z;exact .inl z
    right
    refine ⟨rest A l,n,?_,?_,?_,?_⟩
    · rw [nth_tail,←k _ ((lt_next ..).mpr (zero_bound _ _)),t]
    · rw [nth_tail];exact z
    · intro i h
      rw [nth_tail];exact g _ ((next_le ..).mpr ((lt_next ..).mpr h))
    intro i h
    rw [nth_tail,nth_tail]
    exact k _ ((lt_next ..).mpr ((next_le ..).mpr h))
  rintro ⟨a,c,d,u|u⟩
  · exact .one a c d u
  exact .more a c d u

theorem Ray.active (h : Ray A s r y b) : Active A s r b :=
  let k := ray_iff.mp h
  ⟨k.1,k.2.1,k.2.2.1⟩

theorem Ray.relax (h : Ray A s r y b) (a : i≤r) : Ray A s i y b := by
  obtain ⟨l,n,u,v,g,k⟩ := h
  exact ⟨l,n,u,v,fun x z => ⟨(g x z).1,(g x z).2.1,a.trans (g x z).2.2⟩,k⟩

#print axioms Ray_def
#print axioms ray_iff

end
end GapStudy.ThreeSort.Local.Arith.Moves
