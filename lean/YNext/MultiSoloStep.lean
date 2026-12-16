import YNext.MultiSoloEdit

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

variable {E : Exchange B} {δ : Hull.Gate B}
open Hull (Low Rich Core)
variable {A C : Key B} {d₀ : ℕ}


namespace Solo
variable (b : Solo m s d) (t : Use m s k g f)
include b

theorem offer (a : Lawful m s) (p : Offer m d k g) : Offer m s k g := by
  rw [Offer,b.same] at p
  refine ⟨p.1,p.2.1,?_⟩
  intro j n l
  have h : listed d j := by unfold listed;rw [b.same];exact n
  exact (p.2.2 _ h l).trans (b.keep _ n (l.trans_le (a.stem.max _ p.1.cut)))

theorem top : listed d (tip B.A (sheet s)) := by
  rw [listed,←b.same];exact b.lawful.stem.top

theorem zero : (stamp m d (tip B.A (sheet s))).slot=0 := by
  rw [(b.lawful.tone b.top).zero,b.same];exact b.single.red

include t

theorem next (a : Lawful m s) : ∃ l, Solo m f l ∧
    stamp m l (tip B.A (sheet f))=stamp m d (tip B.A (sheet s)) := by
  have q := b.single.image t
  have v := b.lawful.valid b.top
  refine reshape_single t.legal q ?_ ?_ b.zero v
  · rw [b.single.ends t,t.old _ a.stem.top]
    exact b.lower
  rw [b.single.ends t]
  exact t.margin_high a t.reply.last a.stem.top b.single.cont b.lower b.zero (b.margin a)

theorem update (a : Lawful m s) : ∃ l, Use m d k g l ∧ Solo m f l := by
  obtain ⟨l,q,e⟩ := b.next t a
  have y := t.reply
  refine ⟨l,⟨by rw [q.same,b.same];exact t.step,q.lawful,?_,?_,?_⟩,q⟩
  · intro j w n
    have u : listed f j := by unfold listed;rw [←q.same];exact n
    have c := y.gate.mono y.gate.cut a.stem.top t.reply.last
    have p := (w.trans_le c).trans_eq (b.single.ends t).symm
    rw [q.keep _ u p,t.low _ w u]
  · intro j n
    rw [listed,b.same] at n
    rcases (a.stem.max _ n).lt_or_eq with p|rfl
    · have l := (y.gate.strict n a.stem.top p).trans_eq (b.single.ends t).symm
      rw [q.keep _ (y.track.icon n).marked l,t.old _ n,b.keep _ n p]
    rw [←b.single.ends t,e]
  intro j n y u p v w
  rw [listed,b.same] at n
  rw [b.same] at u
  rw [b.same,q.same] at w
  rw [b.same,q.same]
  have e := b.single.earlier a n u
  have r := t.reply
  have x := r.track.present n y w
  have hi := (add_le_add_right (w.trans (r.track.distance n y)) (φ B.A k j)).trans_lt
    (r.gate.disjoint y e)
  have h₀ := (a.route.link _ n u).dest a.route
  have q₀ := w.trans_eq (width_hot u)
  have o : listed f (part B.A k (sheet s) (sheet f) (rho B.A (sheet s) j) p) :=
    (r.arc h₀.1 h₀.2.1).marked (q₀.trans (add_right_more _ _ _))
  have c := (r.part_before h₀.1 h₀.2.1 q₀).trans (r.gate.strict h₀.1 a.stem.top
    (h₀.2.2.2.2.trans e))
  rw [b.keep _ n e,q.keep _ o (c.trans_eq (b.single.ends t).symm),
    q.keep _ x (hi.trans_eq (b.single.ends t).symm)]
  exact t.put _ n y u p v w

omit t in
theorem clear (a : Clear T R s) (y : Game T R) : Clear T R d := by
  refine clear_reflect (M:=fun d s => Solo m s d) ?_ b a b.lawful ?_ ?_
  · apply y.internal
    intro Y Γ u h v
    vector_game
  · intro d s e
    rw [e.same]
  intro d s b u k g c
  have h := y.call (b.offer u.1 c.1) u.1 ((y.read _ _).mp c.2).2
  obtain ⟨f,t,z⟩ := u.play h
  obtain ⟨l,q,p⟩ := b.update t u.1
  exact ⟨l,f,q,p,z⟩

end Solo

variable {b : Fin (m+1)}

theorem Single.compress (p : Single s) (a : Clear T R s) (z : Game T R)
    (e : stamp m s (tip B.A (sheet s))=atTop b A 0) (v : Available (rise δ).rev m s)
    (y : Lowers δ A C) :
    ∃ d, Solo m s d ∧ Clear T R d ∧ stamp m d (tip B.A (sheet s))=atTop b C 0 := by
  obtain ⟨d,u,h⟩ := reshape_single a.1 p (by rw [e];exact y.cheaper b 0 0)
    (lower_margin y p.cont a.1 e v) rfl y.after
  exact ⟨d,u,u.clear a z,h⟩

#print axioms Solo.update
#print axioms Solo.clear
#print axioms Single.compress
end
end YNext.Inside.Language.Multi
