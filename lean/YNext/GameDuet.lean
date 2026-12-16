import YNext.GameRow

/-! A numerical supplier obtained by pruning uses the very same
marks. This settles the single two-point row and the single paired
row, including a working top. -/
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
end
end YNext.Inside.Language
