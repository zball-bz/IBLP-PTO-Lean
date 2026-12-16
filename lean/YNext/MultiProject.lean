import YNext.MultiCall

namespace YNext.Inside.Language.Multi
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical YNext.Inside.Case
noncomputable section
variable {n m : ℕ} {B : Case n} [Dimension B] {Y Z J : Type}
variable {s d f g h l v₀ : B.O} {i j k r : B.N}
variable {U V W L : Moment B (m+1)}

variable {R S : Table B (m+1)} {T : Case.Table B}


def swapEnd (s : B.O) (j : B.N) (U : Moment B (m+1)) (i : B.N) :=
  if i=j then U else stamp m s i

theorem lay (s : B.O) (j : B.N) (U : Moment B (m+1)) (p : Stem B.A i) :
    ∃ d, Framed m d ∧ sheet d=i ∧ ∀ x, listed d x → stamp m d x=swapEnd s j U x := by
  have w : CanStamp i (swapEnd s j U) := by
    intro Y Γ x u a b
    have t : Def B.H Γ (fun z => «on» B.A i (x z) ∧
        ((x z=j ∧ packet U=u z) ∨ (x z≠j ∧ packet (stamp m s (x z))=u z))) := by
      vector_form
    exact t.congr fun z => by
      simp only [comp_apply,swapEnd]
      split <;> simp_all only [ne_eq,not_false_eq_true,true_and,false_and,or_false,false_or,
        not_true_eq_false]
  obtain ⟨d,t,r,v⟩ := w.make p
  exact ⟨d,t,r,fun _ e => v _ (r ▸ e)⟩

theorem new_cut (a : Lawful m s) (p : Prune B.A (sheet s) i) (t : Normalize B.A i)
    (v : EndCase (sheet s) i (tip B.A i) (stamp m s (tip B.A i)) U) :
    ∃ d, sheet d=i ∧ Cut m s d ∧ stamp m d (tip B.A (sheet d))=U := by
  obtain ⟨d,h,r,y⟩ := lay s (tip B.A i) U (p.stem a.stem)
  have x : stamp m d (tip B.A (sheet d))=U := by
    rw [r,y _ (by unfold listed;rw [r];exact p.last),swapEnd,if_pos rfl]
  refine ⟨d,r,⟨by rw [r];exact p,by rw [r];exact t,h,?_,?_⟩,x⟩
  · intro j g e
    rw [r] at e
    exact (y j g).trans (if_neg e.ne)
  rw [x,r];exact v

theorem Cut.top (c : Cut m s d) (p : hot B.A (sheet d) (tip B.A (sheet d))) :
    ∀ i, listed d i → stamp m d i=stamp m s i := by
  intro i u
  rcases (c.prune.bounds _ u).eq_or_lt with e|e
  · rw [e];exact c.last.active p
  exact c.keep _ u e


namespace Cut
variable (c : Cut m s d) (t : Use m s k g f) (p : Step B.A (sheet d) k (sheet g) i)
include c t p

theorem land (u : Prune B.A (sheet f) i) :
    ∃ h, sheet h=i ∧ Cut m f h ∧ Moved m d k h := by
  let j := tip B.A (sheet d)
  have q := p.reply
  have l : φ B.A k j≤tip B.A i := (add_right_more _ _ _).trans_eq q.track.tip.symm
  have hs := t.reply.track.icon c.prune.endAt
  have hd := q.track.icon c.prune.last
  have m₀ := t.old _ c.prune.endAt
  by_cases b : hot B.A (sheet d) j
  · have x := u.tail.change.active (q.tipHot.mpr b)
    obtain ⟨h,e,v,y⟩ := new_cut t.legal u p.canonical
      (U:=stamp m f (tip B.A i)) (.inl ⟨x.2,x.1,rfl⟩)
    refine ⟨h,e,v,?_⟩
    intro r a
    have a₀ := q.track.icon a
    have g₀ : listed h (φ B.A k r) := by unfold listed;rw [e];exact a₀.marked
    have x₀ : hot B.A (sheet h) (tip B.A (sheet h)) := by rw [e];exact q.tipHot.mpr b
    rw [v.top x₀ _ g₀,t.old _ (c.prune.sub a),c.top b _ a]
  have j₀ : tip B.A i=φ B.A k j := by rw [q.track.tip,width_cold b,add_zero]
  have n := mt q.tipHot.mp b
  have y : EndCase (sheet f) i (tip B.A i) (stamp m f (tip B.A i)) (stamp m d j) := by
    rw [j₀,m₀]
    rw [j₀] at n
    exact c.last.image hs hd (q.gate.positive q.last) n
  obtain ⟨h,e,v,z⟩ := new_cut t.legal u p.canonical y
  refine ⟨h,e,v,?_⟩
  intro r a
  rcases (c.prune.bounds _ a).eq_or_lt with r₀|r₀
  · rw [e,j₀] at z
    rw [r₀];exact z
  have w : listed h (φ B.A k r) := by unfold listed;rw [e];exact (q.track.icon a).marked
  have m' := (q.gate.strict a q.src.1.stem.top r₀).trans_le l
  rw [v.keep _ w (by rw [e];exact m'),t.old _ (c.prune.sub a),c.keep _ a r₀]

omit c t [Dimension B] in
theorem low_bound : φ B.A k (P B.A k)≤tip B.A i :=
  p.reply.out.1.stem.max _ (p.reply.track.icon p.reply.gate.cut).marked

end Cut

#print axioms Cut.land

namespace Cut
variable (c : Cut m s d) (t : Use m s k g f) (p : Step B.A (sheet d) k (sheet g) (sheet h))
    (v : Cut m f h)

include t p v
theorem copied : Copies m k g h := by
  intro i e b
  rw [v.keep _ b (e.trans_le (low_bound p))]
  exact t.low i e (v.prune.sub b)

include c
omit t in
theorem inserted (b : listed d i) (l : P B.A k≤ i) (z : hot B.A (sheet d) i)
    (w : j≤width B.A k (sheet d) (sheet h) i) :
    stamp m h (φ B.A k i+j)=stamp m f (φ B.A k i+j) := by
  have a := p.reply.track.present b l w
  rcases (c.prune.bounds _ b).eq_or_lt with e|e
  · have u := p.reply.tipHot.mpr (e ▸ z)
    exact v.top u _ a
  have r := p.reply
  have y := (add_le_add_right (w.trans (r.track.distance b l)) (φ B.A k i)).trans_lt
    (r.gate.disjoint l e)
  exact v.keep _ a (y.trans_le ((add_right_more _ _ _).trans_eq r.track.tip.symm))

theorem fill (a : Lawful m s) : Fill m d k h := by
  intro i b l z j j₀ w
  have o := (c.old_hot a b z).2
  have e := Ray.info o a.route
  have u : midLen B.A k (sheet d) (sheet h) (rho B.A (sheet d) i)=
      midLen B.A k (sheet s) (sheet f) (rho B.A (sheet d) i) := by
    unfold midLen mid Arith.Moves.q
    rw [c.prune.raw,v.prune.raw]
  have w' := w.trans_eq ((width_hot z).trans u)
  have m₀ : base B.A k≤rho B.A (sheet d) i :=
    le_of_not_gt fun r => j₀.not_ge (w'.trans_eq (t.reply.narrow e.1 e.2.1 r))
  have y := t.ray o m₀ j₀ w'
  rw [c.inserted p v b l z w,(c.change b).active z]
  let x := rho B.A (sheet d) i
  have q : part B.A k (sheet d) (sheet h) x j=part B.A k (sheet s) (sheet f) x j := by
    unfold Arith.Moves.part mid Arith.Moves.q
    rw [c.prune.raw,v.prune.raw]
  have d₀ := (c.lawful a).route
  have n := (d₀.link _ b z).dest d₀
  have s₀ := p.reply.arc n.1 n.2.1
  have a₀ := s₀.marked (j:=j) ((w.trans_eq (width_hot z)).trans (add_right_more _ _ _))
  have before := (p.reply.part_before n.1 n.2.1 (w.trans_eq (width_hot z))).trans
    (p.reply.gate.strict n.1 b n.2.2.2.2)
  have cap := p.reply.out.1.stem.max _ (p.reply.track.icon b).marked
  rw [v.keep (part B.A k (sheet d) (sheet h) x j) a₀ (before.trans_le cap),q]
  exact y

omit p v in
theorem extend (a : Lawful m s) (u : Gate B.A k (sheet d)) :
    ∃ h, Use m d k g h ∧ Cut m f h := by
  have z := c.prune.back t.step u (t.blue a)
  obtain ⟨h,y,b,w⟩ := c.land t z.step z.smaller
  have q : Step B.A (sheet d) k (sheet g) (sheet h) := by rw [y];exact z.step
  exact ⟨h,⟨q,b.lawful t.legal,copied t q b,w,c.fill t q b a⟩,b⟩

end Cut

#print axioms Cut.fill
#print axioms Cut.extend
end
end YNext.Inside.Language.Multi
