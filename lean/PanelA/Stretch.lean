import PanelA.Sides

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m a c : A.N}

namespace Reply
variable (d : Reply A s k t)
include d

theorem stretch (g : edge A s x y) (p : P A k≤x) :
    midLen A k s t y=width A k s t x ∧
      ∀ j, j≤width A k s t x → part A k s t y j=φ A k x+j := by
  have h := d.gate.disjoint p g.lt
  have r := d.track.distance g.left p
  have v {j} (l : j≤width A k s t x) := d.track.present g.left p l
  have b := arc_span A t (φ A k x) (φ A k y) (width A k s t x) d.out.1.stem
    ⟨v le_rfl,(d.track.icon g.right).marked,
      (add_le_add_right r _).trans_lt h,d.track.attachTo _ _ g p⟩ (fun _ e => v e)
  unfold midLen part mid
  rw [g.qeq];exact b

theorem mid_length (g : edge A s x y) (p : P A k≤x) :
    midLen A k s t y=width A k s t x := (d.stretch g p).1

theorem partEq (g : edge A s x y) (p : P A k≤x)
    (l : j≤width A k s t x) : part A k s t y j=φ A k x+j := (d.stretch g p).2 j l

omit d in
theorem partEnd (A : World) (k s t y : A.N) :
    part A k s t y (midLen A k s t y+1)=φ A k y := at_end ..

theorem partFirst (n : on A s y) (h : 0<y) (l : y<base A k) :
    part A k s t y 1=y :=
  (d.track.allLeg n h).fixed (l.trans_le d.gate.le) l.le

theorem narrow (n : on A s y) (h : 0<y) (l : y<base A k) :
    midLen A k s t y=0 := by
  have a := (d.arc n h).head
  change edge A t _ (part A k s t y 1) at a
  rw [d.partFirst n h l] at a
  apply arc_single _ _ _ _ d.out.1.stem
  rw [d.gate.old l];exact a

theorem narrowWidth (n : on A s i) (z : hot A s i) (l : rho A s i<base A k) :
    width A k s t i=0 := by
  have q := (d.src.1.link _ n z).dest d.src.1
  rw [width_hot z,d.narrow q.1 q.2.1 l]

theorem partAfter (g : edge A s x y) :
    edge A t (φ A k x) (part A k s t y 1) := by
  rw [part,g.qeq]
  exact (d.arcAlong g).head

theorem part_before (n : on A s y) (h : 0<y) (l : j≤midLen A k s t y) :
    part A k s t y j<φ A k y := (d.arc n h).atLt d.out.1.stem l

theorem part_on (n : on A s y) (h : 0<y) (l : j≤midLen A k s t y+1) :
    on A t (part A k s t y j) := (d.arc n h).marked l

end Reply

theorem ray_width (A : World) (s k t y b : A.N) :
    Reply A s k t → Ray A s y y b → base A k≤y →
      P A k≤b ∧ width A k s t b=midLen A k s t y := by
  refine strong4 (F:=fun A s k t y b => Reply A s k t → Ray A s y y b → base A k≤y →
      P A k≤b ∧ width A k s t b=midLen A k s t y)
    (by intros;route_form) A s k t y ?_ b
  intro b ih d r l
  obtain ⟨n,a,u⟩ := r.active
  refine ⟨le_of_not_gt fun h => l.not_gt
    (u.trans_lt (d.gate.hotBelow d.src.1 n a h).2),?_⟩
  rw [width_hot a]
  rcases u.eq_or_lt with eq|u
  · rw [eq]
  have g : Ray A s (rho A s b) (rho A s b) b := (d.src.1.link _ n a).stack
  have z := r.split d.src.1 g u
  have c := g.incoming d.src.1
  have j := ih _ (c.lt.trans (g.info d.src.1).2.2.2.2) d z l
  rw [d.mid_length c j.1,j.2]

#print axioms ray_width

end
end GapStudy.ThreeSort.Local.Arith.Moves
