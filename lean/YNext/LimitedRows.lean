import YNext.LimitedReceipt

/-! A single-row test only calls the exact cut position. Thus for
a two-point or paired row the horizon need only dominate that mark. -/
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

variable {H : Moment B (m+1)}


theorem Clear.bounded_blocks (a : Clear T R s) (z : CapGame T R H) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) (e : 0<pivot B.A r) :
    ∀ j, ∃ d, KeptBlock m s r j d ∧ Clear T R d := by
  have b : Numeric (fun j => ∃ d, KeptBlock m s r j d ∧ Clear T R d) := by
    apply z.numeric
    intro Y Γ x p q
    game_form
  apply Case.walk _ b
  · exact ⟨s,first_block ..,a⟩
  rintro j ⟨d,t,w⟩
  obtain ⟨g,c⟩ := u j d t w (h.gate a.1.live e j)
  obtain ⟨d',p,q⟩ := a.play c
  rw [←add_one]
  exact ⟨d',next_block p,q⟩

theorem Clear.bounded_single (a : Clear T R s) (z : CapGame T R H) (h : Usual B.A (sheet s) r)
    (u : Provided T R s r) :
    T.good (append B.A (raw B.A (sheet s)) r) := by
  apply T.rule_all
  intro i
  rcases (zero_bound B.A (pivot B.A r)).eq_or_lt with l|l
  · rw [zero_row B.A _ _ _ l.symm,a.1.live.2.2.canonical]
    exact a.good
  obtain ⟨j,k,v⟩ := one_of_blocks B.A (sheet s) r i
  obtain ⟨d,h₀,p⟩ := a.bounded_blocks z h u l j
  rw [v,←h₀.1.table a.1.live]
  exact T.take p.1.live.2.2.canonical p.good k


theorem limited_given (a : Clear T R d) (z : CapGame T R H) (v : Given B.A k (sheet s) (sheet d) j) :
    ∃ g, Supply B.A k (sheet s) (sheet g) ∧ Clear T R g ∧
      ∀ i, listed g i → stamp m g i=stamp m d i := by
  have e := v.icon _ v.smaller.last
  obtain ⟨g,y,c,w⟩ := new_cut a.1 v.smaller v.canonical
    (U:=stamp m d (tip B.A j)) (.inl ⟨e.start,e.slot,rfl⟩)
  refine ⟨g,by rw [y];exact v.supply,c.limited z a,fun i h => ?_⟩
  rcases (c.prune.bounds _ h).eq_or_lt with p|p
  · rw [p,w,y]
  exact c.keep i h p


theorem Clear.bounded_equal (a : Clear T R s) (z : CapGame T R H) (w : Usual B.A (sheet s) r)
    (e : minPt B.A r=pivot B.A r) (l₀ : stamp m s (pivot B.A r)≤H) : T.good (append B.A (raw B.A (sheet s)) r) := by
  apply a.bounded_single z w
  intro j d h u k
  have p := h.1.twoSide w.literal k a.1.live e
  obtain ⟨g,x,v,y⟩ := limited_given u z (p.supply k a.1.route u.1.route)
  refine ⟨g,z.call ⟨k,x,?_⟩ a.1 v (by rw [blockP w.literal];exact l₀)⟩
  intro i n l
  rw [y _ (x.low.point _ n l).marked]
  rw [blockP w.literal,←e] at l
  rw [k.old (i:=i) (by rw [blockBase w.literal];exact l)]
  exact h.fixed w.literal n l

theorem Clear.bounded_two (a : Clear T R s) (z : CapGame T R H) (h : PairRow B.A (sheet s))
    (l₀ : stamp m s (tip B.A (sheet s))≤H) :
    T.good (append B.A (raw B.A (sheet s)) (twoRow B.A (sheet s))) := by
  obtain ⟨_,p,b,_⟩ := Arith.Moves.two_read B.A (tip B.A (sheet s)) (nxt B.A (sheet s))
  exact a.bounded_equal z (two_usual a.1.route h.reach) (b.trans p.symm)
    (by rw [p];exact l₀)


theorem Clear.bounded_duet (a : Clear T R s) (z : CapGame T R H) (l : Locked T R δ)
    (w : Duet B.A (sheet s) r) (e : Pairing δ m s r) (l₀ : placeAt δ m s (pivot B.A r)≤H) :
    T.good (append B.A (raw B.A (sheet s)) r) := by
  apply a.bounded_single z (w.usual a.1.route)
  intro j d h u k
  obtain ⟨g,x,v,y⟩ := limited_given u z (w.supply h.1 k a.1.live)
  suffices q : Fixed δ m s (block B.A (sheet s) r j) g by
    obtain ⟨f,_,t⟩ := z.restore l a.1 k x (by rw [blockP w.literal];exact e.1) v q
      (by rw [blockP w.literal];exact l₀)
    exact ⟨f,t⟩
  intro i n t
  rw [y _ (x.low.point _ n t).marked]
  rw [blockP w.literal] at t
  rcases lt_or_ge i (minPt B.A r) with b|b
  · rw [k.old (i:=i) (by rw [blockBase w.literal];exact b)]
    exact (h.fixed w.literal n b).trans (Exchange.below (E:=rise δ) (e.2.1 i n b)).symm
  rw [w.site k n b t,h.2 _ (w.pair _ n b t).marked,e.2.2 _ n b t]


#print axioms Clear.bounded_two
#print axioms Clear.bounded_duet
end
end YNext.Inside.Language
