import Station.Prefix

/-! Ordinary arrows at positive stations and their action on all
earlier names. Only an arrow on the current segment may move them. -/
namespace GapStudy.Station
open IBLP GapStudy.Refutation Refutation.Lineage
variable {m i j k n s t u v w x y z : ℕ} {f g h : Fn} {B E : Book}
  {a b c : Mark m}

abbrev Move (a b : Mark m) := (lineages m).Change a b

structure Follows (d : Move a b) (f : Fn) : Prop where
  old : ∀ z, Mark.prev z a → d.act z=z
  here : ∀ z, Mark.same z a → d.act z=key m b.book b.level (f z.column)

structure Arc (s : ℕ) (d : Move a b) : Prop where
  grade : s ≤ m
  prev : (lineages m).Prev a b
  proof : ∃ f, Through m b.book s a.level a.column b.level b.column f ∧ Follows d f

namespace Arc
variable {d : Move a b}

theorem early (p : Arc s d) (z) (l : Mark.prev z a) : d.act z=z := by
  obtain ⟨_,_,k⟩ := p.proof
  exact k.old _ l

theorem same (p : Arc s d) (e : Mark.same a b) :
    d.agrees (inc (T:=lineages m) e) := by
  obtain ⟨g,l,k⟩ := p.proof
  intro z q
  rcases prev_or.mp q with t|t
  · exact k.old _ t
  change d.act z=z
  rw [k.here z t,l.wire.small e.1 t.2.2.1]
  exact (Mark.same_same t e).2.2.2.symm

theorem lower (p : Arc s d) (b : t ≤ s) : Arc t d := by
  obtain ⟨g,l,k⟩ := p.proof
  exact ⟨b.trans p.grade,p.prev,g,l.low b,k⟩

theorem eq (p : Arc s d) {e : Move a b} (v : d.agrees e) : Arc s e := by
  obtain ⟨g,l,k⟩ := p.proof
  exact ⟨p.grade,p.prev,g,l,fun z t => (v z ⟨false,t⟩).symm.trans (k.old _ t),
    fun z t => (v z ⟨true,t⟩).symm.trans (k.here _ t)⟩

theorem unpack {d : Move a (key m B v j)} (p : Arc s d) :
    ∃ f, Through m B s a.level a.column v j f ∧
    (∀ z, Mark.prev z a → d.act z=z) ∧
    (∀ z, Mark.same z a → d.act z=key m B v (f z.column)) := by
  obtain ⟨f,l,k⟩ := p.proof
  have r : Front (key m B v j).book B v (top m j) := (Front.taken _ _ _).symm
  refine ⟨f,l.move (r.low (cell_mono le_rfl p.grade)),k.old,?_⟩
  intro z e
  rw [k.here _ e,key_level]
  exact key_restrict _ (l.wire.lower e.2.2.1).le _ _

theorem on {d : Move (key m B u i) (key m B v j)} (p : Arc s d) :
    ∃ f, Through m B s u i v j f ∧
    (∀ z, Mark.prev z (key m B u i) → d.act z=z) ∧
    (∀ x, 0<x → x < i → d.act (key m B u x)=key m B v (f x)) := by
  obtain ⟨f,l,e,t⟩ := p.unpack
  exact ⟨f,l,e,fun _ a h => t _ (same_spot.mpr ⟨rfl,a,h⟩)⟩

end Arc

theorem Wire.precedes (e : Wire m B s u i v j f) (p : 0 < i) :
    (lineages m).Prev (key m B u i) (key m B v j) := by
  rcases e.levels.eq_or_lt with t|t
  · exact ⟨true,same_spot.mpr ⟨t,p,e.progress t⟩⟩
  exact ⟨false,prev_spot.mpr ⟨t,p,e.limit t⟩⟩

theorem from_edge (p : 0 < i) (l : s≤m) (a : Through m B s u i v j f)
    {d : Move (key m B u i) (key m B v j)}
    (old : ∀ z, Mark.prev z (key m B u i) → d.act z=z)
    (here : ∀ x, 0<x → x < i → d.act (key m B u x)=key m B v (f x)) : Arc s d := by
  have r : Front B (key m B v j).book v (top m j) := Front.taken _ _ _
  refine ⟨l,a.wire.precedes p,f,a.move (r.low (cell_mono le_rfl l)),old,?_⟩
  intro z t
  obtain ⟨_,d1,d2,q⟩ := same_key.mp t
  exact (congrArg d.act q).trans ((here _ d1 d2).trans
    (key_restrict _ (a.wire.lower d2).le m v).symm)

theorem across (p : 0 < i) (l : s≤m) (a : Across m B s u i j)
    (e : Mark.same (key m B u i) (key m B u j)) :
    Arc s (inc (T:=lineages m) e) :=
  from_edge p l a (fun _ _ => rfl) (fun x _ q => by rw [jump_old _ q];rfl)

/-- The action of a genuine ordinary arrow. -/
def forward (a : Wire m B s u i v j f) : Move (key m B u i) (key m B v j) where
  act z := if z.level<u then z else key m B v (f z.column)
  prior := by
    intro t z p
    cases t with
    | false =>
      obtain ⟨e,q,d,h⟩ := prev_key.mp p
      rw [if_pos e]
      exact prev_key.mpr ⟨e.trans_le a.levels,q,d,h⟩
    | true =>
      obtain ⟨e,q,d,h⟩ := same_key.mp p
      rw [if_neg (by omega : ¬z.level<u)]
      have j := a.inc.lt q d.le
      exact same_spot.mpr ⟨rfl,Nat.lt_of_le_of_lt (Nat.zero_le _) j,a.lower d⟩
  inside := by
    intro y t l x p
    rcases prev_or.mp t with h|h
    · have y0 := (prev_key.mp h).1
      have t : x.level<u := by
        cases l
        · exact (show Mark.prev x y from p).1.trans y0
        exact (show Mark.same x y from p).1.trans_lt y0
      rwa [if_pos y0,if_pos t]
    obtain ⟨t0,_,b,d⟩ := same_key.mp h
    rw [if_neg (not_lt_of_ge t0.ge)]
    cases l
    · obtain ⟨e,q,z,j⟩ := prev_key.mp (Mark.prev_same p h)
      rw [if_pos e]
      exact prev_key.mpr ⟨e.trans_le a.levels,q,z,j⟩
    obtain ⟨e,q,z,j⟩ := same_key.mp (Mark.same_same p h)
    rw [if_neg (not_lt_of_ge e.ge)]
    have g := a.inc.lt q z.le
    exact same_spot.mpr ⟨rfl,Nat.lt_of_le_of_lt (Nat.zero_le _) g,
      a.inc.lt (show Mark.same x y from p).2.2.1 b.le⟩

theorem along (p : 0 < i) (l : s≤m) (a : Through m B s u i v j f) :
    Arc s (forward a.wire) :=
  from_edge p l a (fun _ t => if_pos (prev_key.mp t).1)
    (fun _ _ _ => if_neg (Nat.lt_irrefl _))

#print axioms along
end GapStudy.Station
