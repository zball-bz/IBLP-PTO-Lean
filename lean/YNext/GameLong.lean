import YNext.GameDuet

/-! The long row. The two endpoints remain adjacent at their
images, even before the last supplier has been edited. -/
namespace YNext.Inside.Language
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Thin
open Reduct Function Bare
open Bare.Endpoint hiding Live Gate closed
open OmegaY.PTO.Gap.Thin.Bare.Endpoint.Local (Term Def Map Eval)
open BoundedDef (up)
open Clock (Stage Ord brim Moment Seen)
open GapStudy.ThreeSort.Local
open GapStudy.ThreeSort.Local.Arith.Moves
open GapStudy.ThreeSort.Local.Arith (World)
open scoped Classical
noncomputable section
variable {n m : ℕ} {B : Case n} {Y Z J : Type}



open scoped YNext.Inside.Case

variable {s d f g h l v₀ : B.O} {i j k r : B.N}

variable {L : Moment B (m+1)}

open Clock (Table Knows Until Script)

variable {R S : Table B (m+1)} {T : Case.Table B} {U V W : Moment B (m+1)}

variable {E : Exchange B} {δ : Hull.Gate B}

open Hull (Low Rich Core)

variable {b : Fin (m+1)}


theorem Lawful.clone (a : Lawful m s) (v : Lawful m d) {x y : B.N}
    (p : Arith.Moves.edge B.A (sheet s) i j) (c : slot B.A (sheet s) j=1)
    (h : listed d x) (t : listed d y) (l : x<y)
    (u : stamp m d x=stamp m s i) (w : stamp m d y=stamp m s j) :
    Arith.Moves.edge B.A (sheet d) x y := by
  have b := (a.tone p.right).one.mpr c
  have e := (a.edge _ _ p).2 (fun o => (pos_one B.A).ne' (c.symm.trans (a.stem.begins _ p.right o)))
  obtain ⟨_,g,f⟩ := e.beforeOne b
  exact v.blue_adjacent h t l (by rw [u,w,e.1]) (by rw [u,w,g]) (by rw [u,w,f])
    (by rw [w,b])

theorem KeptBlock.cold (h : KeptBlock m s r j d) (e : ¬hot B.A (sheet s) (tip B.A (sheet s))) :
    ¬hot B.A (sheet d) (tip B.A (sheet d)) := by
  rcases h.1 with ⟨_,q⟩|⟨_,_,q⟩
  · rw [q];exact e
  exact mt q.tipHot.mp e

theorem KeptBlock.last (h : KeptBlock m s r j d) (a : Literal B.A r) (p : LastPair s i)
    (v : Lawful m s) (w : Lawful m d) :
    LastPair d (prev B.A (block B.A (sheet s) r j) i) := by
  have t := h.1.last a (fun e => (p.idle e).elim)
  have x := h.1.point p.adj.left
  have u := h.1.point p.adj.right
  refine ⟨?_,by rw [t,u.slot];exact p.blue,h.cold p.idle,?_,mt x.start.mp p.cont⟩
  · rw [t]
    exact v.clone w p.adj p.blue x.marked u.marked (h.1.strict p.adj.left p.adj.right p.adj.lt)
      (h.2 _ p.adj.left) (h.2 _ p.adj.right)
  exact (zero_bound _ _).trans_lt (h.1.strict v.stem.root p.adj.left p.pos)

theorem Clear.three (a : Clear T R s) (z : Game T R) (p : Triple B.A (sheet s) i)
    (o : i=0 → start B.A (sheet s) i) (u : stamp m s i=crown B b 0) :
    T.good (append B.A (raw B.A (sheet s)) (threeRow B.A (sheet s) i)) := by
  let r := threeRow B.A (sheet s) i
  have t := threeWay p.edge p.slot p.cold
  obtain ⟨l,e,y,_⟩ := three_read B.A i (tip B.A (sheet s)) (nxt B.A (sheet s))
  apply a.single z (three_usual a.1.route p.edge p.slot p.reach)
  intro j d h v k
  let K := block B.A (sheet s) r j
  let x := prev B.A K i
  have hi := h.1.point p.edge.left
  have hp := h.1.point p.edge.right
  have q := h.1.last l (fun e => (p.cold e).elim)
  have adj : edge B.A (sheet d) x (tip B.A (sheet d)) := by
    rw [q]
    exact a.1.clone v.1 p.edge p.slot hi.marked hp.marked
      (h.1.strict p.edge.left p.edge.right p.edge.lt) (h.2 _ p.edge.left) (h.2 _ p.edge.right)
  have root (f : x=0) : start B.A (sheet d) x := by
    apply hi.start.mpr
    apply o
    refine le_antisymm ?_ (zero_bound B.A i)
    exact le_of_not_gt fun g =>
      ((h.1.strict a.1.stem.root p.edge.left g).trans_eq f).not_ge (zero_bound _ _)
  have a₀ : flag B.A (sheet s) (minPt B.A r)≠0 ↔ start B.A (sheet d) x := by
    unfold r threeRow
    rw [y];exact hi.start.symm
  obtain ⟨f,m₀,m₁,m₂,m₃⟩ := v.long_return z adj
    (by rw [q,hp.slot];exact p.slot) (h.cold p.cold) root a₀ ((h.2 _ p.edge.left).trans u)
  have t₀ : tip B.A (sheet d)=φ B.A K i := by
    have g := t.image_tip l k h.1
    rw [y] at g;exact g
  refine ⟨f,z.call ⟨k,?_,?_⟩ a.1 m₁⟩
  · rw [m₀];exact t.supply a.1.route l k h.1 a.1.live
  intro b n b₀
  rw [blockP l,e] at b₀
  rcases (a.1.stem.tight _ _ _ p.edge n b₀).eq_or_lt with e₀|e₀
  · subst b
    exact ((congrArg (stamp m f) t₀.symm).trans m₂).trans (h.2 _ p.edge.left)
  have l₀ : b<minPt B.A r := e₀.trans_eq y.symm
  have fix := h.1.fixed l l₀
  have s₀ := h.1.strict n p.edge.left e₀
  have w := (h.1.point n).marked
  rw [fix] at s₀ w
  rw [k.old (i:=b) (by rw [blockBase l];exact l₀),m₃ _ w s₀,h.fixed l n l₀]

#print axioms Clear.three
end
end YNext.Inside.Language
