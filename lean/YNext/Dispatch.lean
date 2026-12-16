import YNext.Ordered

/-! At a copied seam, the left prefix comes from the previous partial
column. Everything else comes from old parent cells of the current
block. These facts are purely about the two numeric parent functions. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

namespace Rules
variable (r : Rules p R)
include r

theorem low_at_edge (up : p.upper=true) (e : R.low t (p.edge b)=some x) :
    t<R.height (p.edge b) := by
  rw [←p.last_at,r.low p.sl.le le_rfl (by have:=p.sl;omega) (fun _ => .inl up)] at e
  obtain ⟨i,h,_⟩ := Option.map_eq_some_iff.mp e
  have q : p.back b p.last t<p.top := p.L.parent_source (p:=i) h
  rw [←p.last_at,r.height le_rfl (fun _ => up)]
  change _<p.top+_
  rw [back] at q;split at q <;> omega

theorem low_split (u : y≤p.edge (b+1)) (a : B (t+1)≤p.atStep R (b+1) y)
    (e : R.low t y=some x) :
    (y≤p.edge b ∧ B (t+1)≤p.atStep R b y) ∨
    (∃ j i, p.src≤j ∧ j≤p.last ∧ y=p.new (b+1) j ∧ x=p.new (b+1) i ∧
      (j=p.src → p.upper=false ∧ p.slot≤t) ∧ (j=p.last → p.upper=true ∨ t<p.slot) ∧
      p.old.low (p.back (b+1) j t) j=some i) := by
  by_cases h : y≤p.edge b ∧ B (t+1)≤p.atStep R b y
  · exact .inl h
  have l : p.edge b≤y := le_of_not_gt fun w =>
    h ⟨w.le,by rwa [BlockStep.from_old w] at a⟩
  obtain ⟨j,w,z,rfl⟩ := p.cover l u
  have c : j=p.src → p.upper=false ∧ p.slot≤t := by
    intro q
    subst j
    rw [p.overlap] at h e
    cases d : p.upper with
    | false =>
      refine ⟨rfl,le_of_not_gt (fun lt => h ⟨le_rfl,?_⟩)⟩
      rw [atStep,p.span_last,p.lower_end d];exact B_le lt
    | true =>
      exact (h ⟨le_rfl,by
        rw [atStep,p.span_last]
        exact p.entire_low (r.low_at_edge d e) (.inl d)⟩).elim
  have last : j=p.last → p.upper=true ∨ t<p.slot := by
    intro q
    subst j
    rw [p.last_at,atStep,p.span_last] at a
    exact p.prefix_low a
  rw [r.low w z c last] at e
  obtain ⟨i,old,q⟩ := Option.map_eq_some_iff.mp e
  exact .inr ⟨j,i,w,z,rfl,q.symm,c,last,old⟩

theorem high_split (u : y≤p.edge (b+1)) (a : H (R.height y+1)+t≤p.atStep R (b+1) y)
    (e : R.high t y=some x) :
    (y≤p.edge b ∧ H (R.height y+1)+t≤p.atStep R b y) ∨
    (∃ j i, p.src≤j ∧ j≤p.last ∧ y=p.new (b+1) j ∧ x=p.new (b+1) i ∧
      (j=p.src → p.upper=true → p.slot≤t) ∧ (j=p.last → p.upper=true ∧ t<p.slot) ∧
      p.old.high t j=some i) := by
  by_cases h : y≤p.edge b ∧ H (R.height y+1)+t≤p.atStep R b y
  · exact .inl h
  have l : p.edge b≤y := le_of_not_gt fun w =>
    h ⟨w.le,by rwa [BlockStep.from_old w] at a⟩
  obtain ⟨j,w,z,rfl⟩ := p.cover l u
  have c : j=p.src → p.upper=true → p.slot≤t := by
    intro q v
    subst j
    rw [p.overlap] at h
    exact le_of_not_gt fun lt => h ⟨le_rfl,by
      rw [atStep,p.span_last]
      exact p.entire_high _ ⟨v,lt⟩⟩
  have last : j=p.last → p.upper=true ∧ t<p.slot := by
    intro q
    subst j
    rw [p.last_at] at a
    exact r.high_last a
  rw [r.high w z c last] at e
  obtain ⟨i,old,q⟩ := Option.map_eq_some_iff.mp e
  exact .inr ⟨j,i,w,z,rfl,q.symm,c,last,old⟩

theorem low_left (u : y≤p.edge b) (a : B (t+1)≤p.atStep R b y)
    (e : R.low t y=some x) : x<y := by
  induction b generalizing x y t with
  | zero =>
    rw [p.edge_0] at u
    have v : y=p.last → p.upper=true ∨ t<p.slot := by
      rintro rfl
      rw [atStep,p.edge_0,p.span_last] at a
      exact p.prefix_low a
    rw [r.low0 u v] at e
    exact (p.L.row t).parent_left e
  | succ b ih =>
    rcases r.low_split u a e with ⟨v,w⟩|⟨j,i,_,_,rfl,rfl,_,_,q⟩
    · exact ih v w e
    exact p.new_lt ((p.L.row _).parent_left q) _

theorem high_left (u : y≤p.edge b) (a : H (R.height y+1)+t≤p.atStep R b y)
    (e : R.high t y=some x) : x<y ∧ R.height x<R.height y := by
  induction b generalizing x y t with
  | zero =>
    rw [p.edge_0] at u
    have v : y=p.last → p.upper=true ∧ t<p.slot := by
      intro h;subst y;rw [←p.edge_0] at a;exact r.high_last a
    rw [r.high0 u v] at e
    have l : x<y := (p.U.row t).parent_left e
    have t := r.height u (fun h => (v h).1) 0
    rw [p.initial,p.inc_zero,Nat.add_zero] at t
    rw [t,r.before (l.trans_le u)]
    exact ⟨l,(p.support e).2⟩
  | succ b ih =>
    rcases r.high_split u a e with ⟨v,w⟩|⟨j,i,_,h,rfl,rfl,_,last,q⟩
    · exact ih v w e
    have l : i<j := (p.U.row t).parent_left q
    refine ⟨p.new_lt l _,?_⟩
    have v := (p.support q).2
    have d := p.paired q (b+1)
    rw [r.height (l.trans_le h).le (by omega),r.height h (fun e => (last e).1)]
    rcases Nat.eq_zero_or_pos (p.inc (b+1) i) with z|z
    · omega
    rw [(d.together z).2]
    omega

end Rules
end Plan
end YNext.Band
