import PanelA.Factor

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! A contiguous marked arc has one unique list of interior
addresses. Its code is always canonical, even for an empty interval. -/
open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

abbrev listCode := lift (Primrec.encode.comp nums_rec).to_comp
theorem listCode_def : DefArrow listCode := lift_def _
@[simp] theorem listCode_std (a : ℕ) : listCode genuine a=encode (nums a) := eval_lift _ _

def Arc (A : World) (s x l y : A.N) :=
  listCode A l=l ∧ ∀ j, j≤len A l →
    edge A s (atStep A x l y j) (atStep A x l y (j+1))
theorem Arc_def {Γ : Context} {s x l y : Value Γ} (h0 : Term Γ s) (h1 : Term Γ x) (h2 : Term Γ l) (h3 : Term Γ y) :
    Def Γ (fun A w => Arc A (s A w) (x A w) (l A w) (y A w)) := by
  unfold Arc
  route_form


theorem edge.left (d : edge A s x y) : on A s x := d.1
theorem edge.right (d : edge A s x y) : on A s y := d.2.1
theorem edge.lt (d : edge A s x y) : x<y := d.2.2.1
theorem edge.qeq (d : edge A s x y) : q A s y=x := d.2.2.2

theorem Stem.immediate (d : Stem A s) (a : on A s x) (b : on A s y) (l : x<y)
    (c : ∀ z, on A s z → z<y → z≤x) : edge A s x y := by
  have f := d.parent _ b ((zero_bound _ _).trans_lt l)
  exact ⟨a,b,l,le_antisymm (c _ f.left f.lt) (d.tight _ _ _ f a l)⟩

theorem Stem.unique (d : Stem A s) (e : edge A s x y) (f : edge A s x z) : y=z := by
  apply le_antisymm
  · exact le_of_not_gt fun t => f.lt.not_ge (d.tight _ _ _ e f.right t)
  exact le_of_not_gt fun t => e.lt.not_ge (d.tight _ _ _ f e.right t)

theorem Stem.between (d : Stem A s) (e : edge A s x y) (f : on A s z) (l : x<z) : y≤z :=
  le_of_not_gt fun t => l.not_ge (d.tight _ _ _ e f t)

namespace Ordinary
open IBLP IBLP.WF030
variable {s : ℕ}

def frame (d : Stem genuine s) : Board where
  raw := History.diagram (raw genuine s)
  tip := tip genuine s
  on := on genuine s
  bounded := fun {i} p => by
    have t := d.bounded i p
    rwa [le_std,size_std] at t
  node := fun _ => ⟨Pos.top,0,False,none⟩
  off := fun _ => rfl

theorem edge_frame (d : Stem genuine s) (x y : ℕ) :
    edge genuine s x y ↔ (frame d).edge x y := by
  rw [edge,lt_std,q_std]
  exact ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1⟩,h.2.2.2⟩,
    fun h => ⟨h.left,h.right,h.lt,h.qeq⟩⟩

theorem arc_frame (d : Stem genuine s) (x y : ℕ) (l : List ℕ) :
    Arc genuine s x (encode l) y ↔ (frame d).Arc x l y := by
  constructor
  · intro g
    apply Board.Arc.build
    intro i e
    have a := g.2 i (by rw [le_std,len_std,read_nums];exact e)
    rw [add_std,atStep_std,atStep_std,read_nums,edge_frame d] at a
    exact a
  intro a
  refine ⟨by rw [listCode_std,read_nums],?_⟩
  intro j r
  rw [le_std,len_std,read_nums] at r
  rw [add_std,atStep_std,atStep_std,read_nums,edge_frame d]
  exact a.step r

theorem arc_to_frame (d : Stem genuine s) {x y l : ℕ} (h : Arc genuine s x l y) :
    (frame d).Arc x (nums l) y := by
  apply (arc_frame d ..).mp
  rw [←listCode_std,h.1];exact h

theorem arc_exists (d : Stem genuine s) (x y : ℕ) (a : on genuine s x) (b : on genuine s y)
    (l : x<y) : ∃ v, (frame d).Arc x v y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    have z := d.parent y b ((lt_std ..).mpr (Nat.zero_lt_of_lt l))
    have r := (edge_frame d _ _).mp z
    have t := (le_std ..).mp (d.tight _ _ _ z a ((lt_std ..).mpr l))
    rcases t.eq_or_lt with p|p
    · rw [p];exact ⟨_,.single r⟩
    obtain ⟨_,e⟩ := ih _ r.lt z.left p
    exact ⟨_,.snoc e r⟩
end Ordinary

theorem arc_exists (A : World) : ∀ s x y, Stem A s → on A s x → on A s y → x<y →
    Arc A s x (between A (raw A s) x y) y := by
  apply Arith.transfer (P:=fun A => ∀ s x y, Stem A s → on A s x → on A s y → x<y →
    Arc A s x (between A (raw A s) x y) y)
  · route_form
  intro s x y d a b l
  obtain ⟨v,h⟩ := Ordinary.arc_exists d x y a b ((lt_std ..).mp l)
  rw [between_std,Ordinary.arc_frame d]
  exact h.calcInner.symm ▸ h

theorem arc_calculate (A : World) : ∀ s x l y, Stem A s → Arc A s x l y →
    between A (raw A s) x y=l := by
  apply Arith.transfer (P:=fun A => ∀ s x l y, Stem A s → Arc A s x l y →
    between A (raw A s) x y=l)
  · route_form
  intro s x l y d h
  rw [between_std]
  exact (congrArg encode (Ordinary.arc_to_frame d h).calcInner).trans
    ((listCode_std l).symm.trans h.1)

#print axioms arc_exists
#print axioms arc_calculate

end
end GapStudy.ThreeSort.Local.Arith.Moves
