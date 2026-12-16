import YNext.MultiRows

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
variable {A C : Key B} {b : Fin (m+1)} {d₀ : ℕ}

open Arith.Moves.Siblings


theorem copy_given (a : Clear T R d) (z : Game T R) (v : Given B.A k (sheet s) (sheet d) j) :
    ∃ g, Supply B.A k (sheet s) (sheet g) ∧ Clear T R g ∧
      ∀ i, listed g i → stamp m g i=stamp m d i := by
  have e := v.icon _ v.smaller.last
  obtain ⟨g,y,c,w⟩ := new_cut a.1 v.smaller v.canonical
    (U:=stamp m d (tip B.A j)) (.inl ⟨e.start,e.slot,rfl⟩)
  refine ⟨g,by rw [y];exact v.supply,c.clear z a,fun i h => ?_⟩
  rcases (c.prune.bounds _ h).eq_or_lt with p|p
  · rw [p,w,y]
  exact c.keep i h p

theorem KeptBlock.fixed (h : KeptBlock m s r j d) (a : Literal B.A r)
    (n : listed s i) (l : i<minPt B.A r) : stamp m d i=stamp m s i := by
  have u := h.2 _ n
  rwa [h.1.fixed a l] at u

theorem Clear.equal_row (a : Clear T R s) (z : Game T R) (w : Usual B.A (sheet s) r)
    (e : minPt B.A r=pivot B.A r) : T.good (append B.A (raw B.A (sheet s)) r) := by
  apply a.single z w
  intro j d h u k
  have p := h.1.twoSide w.literal k a.1.live e
  obtain ⟨g,x,v,y⟩ := copy_given u z (p.supply k a.1.route u.1.route)
  refine ⟨g,z.call ⟨k,x,?_⟩ a.1 v⟩
  intro i n l
  rw [y _ (x.low.point _ n l).marked]
  rw [blockP w.literal,←e] at l
  rw [k.old (i:=i) (by rw [blockBase w.literal];exact l)]
  exact h.fixed w.literal n l

theorem Clear.two (a : Clear T R s) (z : Game T R) (h : PairRow B.A (sheet s)) :
    T.good (append B.A (raw B.A (sheet s)) (twoRow B.A (sheet s))) := by
  obtain ⟨_,p,b,_⟩ := two_read B.A (tip B.A (sheet s)) (nxt B.A (sheet s))
  exact a.equal_row z (two_usual a.1.route h.reach) (b.trans p.symm)

def Pairing (δ : Hull.Gate B) (m : ℕ) (s : B.O) (r : B.N) :=
  (stamp m s (pivot B.A r)).owner≤δ.val ∧
  (∀ i, listed s i → i<minPt B.A r → (stamp m s i).owner<δ.val) ∧
  ∀ i, listed s i → minPt B.A r≤ i → i<pivot B.A r →
    stamp m s (mate B.A (sheet s) r i)=(rise δ).shiftTime (stamp m s i)

theorem Clear.duet (a : Clear T R s) (z : Game T R) (l : Locked T R δ)
    (w : Duet B.A (sheet s) r) (e : Pairing δ m s r) :
    T.good (append B.A (raw B.A (sheet s)) r) := by
  apply a.single z (w.usual a.1.route)
  intro j d h u k
  obtain ⟨g,x,v,y⟩ := copy_given u z (w.supply h.1 k a.1.live)
  suffices q : Fixed δ m s (block B.A (sheet s) r j) g by
    obtain ⟨f,_,t⟩ := l.call z a.1 k x (by rw [blockP w.literal];exact e.1) v q
    exact ⟨f,t⟩
  intro i n t
  rw [y _ (x.low.point _ n t).marked]
  rw [blockP w.literal] at t
  rcases lt_or_ge i (minPt B.A r) with b|b
  · rw [k.old (i:=i) (by rw [blockBase w.literal];exact b)]
    exact (h.fixed w.literal n b).trans (Exchange.below (E:=rise δ) (e.2.1 i n b)).symm
  rw [w.site k n b t,h.2 _ (w.pair _ n b t).marked,e.2.2 _ n b t]

#print axioms Clear.two
#print axioms Clear.duet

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
    (o : i=0 → start B.A (sheet s) i) (u : stamp m s i=atTop b A 0) (room : Reserve A 1) :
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
    (by rw [q,hp.slot];exact p.slot) (h.cold p.cold) root a₀ ((h.2 _ p.edge.left).trans u) room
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
end YNext.Inside.Language.Multi
