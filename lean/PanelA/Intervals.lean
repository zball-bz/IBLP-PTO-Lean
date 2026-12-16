import PanelA.Arc

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

open Encodable
variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

theorem at_zero (A : World) : ∀ x l y, atStep A x l y 0=x := by
  apply Arith.transfer (P:=fun A => ∀ x l y, atStep A x l y 0=x)
  · route_form
  intro x l y;rw [atStep_std];rfl

theorem at_end (A : World) : ∀ x l y, atStep A x l y (len A l+1)=y := by
  apply Arith.transfer (P:=fun A => ∀ x l y, atStep A x l y (len A l+1)=y)
  · route_form
  intro x l y;rw [add_std,len_std,atStep_std];exact IBLP.WF030.pathEnd

theorem Arc.step (a : Arc A s x l y) (h : j≤len A l) :
    edge A s (atStep A x l y j) (atStep A x l y (j+1)) := a.2 _ h

theorem Arc.head (a : Arc A s x l y) : edge A s x (atStep A x l y 1) := by
  have t := a.step (zero_bound _ _)
  rwa [at_zero,zero_add] at t

theorem Arc.last (a : Arc A s x l y) : edge A s (atStep A x l y (len A l)) y := by
  have t := a.step le_rfl
  rwa [at_end] at t

theorem Arc.marked (a : Arc A s x l y) (h : j≤len A l+1) :
    on A s (atStep A x l y j) := by
  rcases h.eq_or_lt with rfl|h
  · rw [at_end]; exact a.last.right
  exact (a.step (lt_succ.mp h)).left

theorem Arc.strict (a : Arc A s x l y) (g : Stem A s) (u : i<j) (h : j≤len A l+1) :
    atStep A x l y i<atStep A x l y j := by
  suffices t : ∀ s x l y i j, Arc A s x l y → Stem A s → i<j → j≤len A l+1 →
      atStep A x l y i<atStep A x l y j from t _ _ _ _ _ _ a g u h
  apply Arith.transfer (P:=fun A => ∀ s x l y i j, Arc A s x l y → Stem A s → i<j → j≤len A l+1 →
      atStep A x l y i<atStep A x l y j)
  · route_form
  intro s x l y i j a g u h
  rw [le_std,add_std,len_std] at h
  rw [lt_std,atStep_std,atStep_std]
  exact (Ordinary.arc_to_frame g a).strict ((lt_std ..).mp u) h

theorem Arc.atLt (a : Arc A s x l y) (g : Stem A s) (h : i≤len A l) :
    atStep A x l y i<y := by
  have t := a.strict g (lt_succ.mpr h) le_rfl
  rwa [at_end] at t

theorem arc_single (A : World) : ∀ s x y, Stem A s → edge A s x y →
    len A (between A (raw A s) x y)=0 := by
  apply Arith.transfer (P:=fun A => ∀ s x y, Stem A s → edge A s x y →
    len A (between A (raw A s) x y)=0)
  · route_form
  intro s x y g z
  have t := IBLP.WF030.Board.Arc.single ((Ordinary.edge_frame g ..).mp z)
  rw [between_std,len_std,read_nums];exact congrArg List.length t.calcInner

namespace Ordinary
open IBLP.WF030
theorem range_arc {s x y n : ℕ} (h : Stem genuine s)
    (e : (frame h).edge (x+n) y) (a : ∀ j, j≤n → on genuine s (x+j)) :
    (frame h).Arc x (List.range' (x+1) n) y := by
  have adj (z : ℕ) (p : on genuine s z) (t : on genuine s (z+1)) : (frame h).edge z (z+1) :=
    (edge_frame h ..).mp (h.immediate p t ((lt_std ..).mpr (Nat.lt_succ_self z))
      (fun _ _ v => (le_std ..).mpr (Nat.le_of_lt_succ ((lt_std ..).mp v))))
  apply Board.Arc.build
  intro i l
  rw [List.length_range'] at l
  rw [pathRange l]
  rcases l.eq_or_lt with rfl|l
  · have v := pathEnd (x:=x) (l:=List.range' (x+1) i) (y:=y)
    rw [List.length_range'] at v
    rwa [v]
  rw [pathRange l]
  exact adj (x+i) (a i l.le) (a (i+1) l)
end Ordinary

theorem arc_span (A : World) : ∀ s x y n, Stem A s → edge A s (x+n) y →
    (∀ j, j≤n → on A s (x+j)) →
    len A (between A (raw A s) x y)=n ∧
    ∀ j, j≤n → atStep A x (between A (raw A s) x y) y j=x+j := by
  apply Arith.transfer (P:=fun A => ∀ s x y n, Stem A s → edge A s (x+n) y →
    (∀ j, j≤n → on A s (x+j)) →
    len A (between A (raw A s) x y)=n ∧
    ∀ j, j≤n → atStep A x (between A (raw A s) x y) y j=x+j)
  · route_form
  intro s x y n d u v
  rw [add_std,Ordinary.edge_frame d] at u
  have h := Ordinary.range_arc d u (fun j e => by
    have g := v _ ((le_std ..).mpr e)
    rwa [add_std] at g)
  have e : IBLP.WF030.inner (History.diagram (raw genuine s)) x y=List.range' (x+1) n :=
    h.calcInner
  rw [between_std,e,len_std,read_nums,List.length_range']
  refine ⟨rfl,?_⟩
  intro j b
  rw [atStep_std,read_nums,add_std]
  exact IBLP.WF030.pathRange ((le_std ..).mp b)

#print axioms Arc.strict
#print axioms arc_span

end
end GapStudy.ThreeSort.Local.Arith.Moves
