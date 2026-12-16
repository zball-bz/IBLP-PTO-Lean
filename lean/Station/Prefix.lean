import Station.Edge

/-! A derivation uses only the path through its target cell. -/
namespace GapStudy.Station
open IBLP YNext.Band
variable {m i j k n s t u v w x y z : ℕ} {f g h : Fn} {B E L : Book}

structure Front (B E : Book) (v n : ℕ) : Prop where
  old : ∀ u, u<v → B u=E u
  addr : ∀ z, z≤n → (B v).atN z=(E v).atN z
  row : ∀ z, z≤n → (B v).row z=(E v).row z

namespace Front
theorem refl (B : Book) (u n : ℕ) : Front B B u n :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

theorem symm (a : Front B E v n) : Front E B v n :=
  ⟨fun _ h => (a.old _ h).symm,fun _ h => (a.addr _ h).symm,fun _ h => (a.row _ h).symm⟩

theorem trans (a : Front B E v n) (b : Front E L v n) : Front B L v n :=
  ⟨fun _ h => (a.old _ h).trans (b.old _ h),fun _ h => (a.addr _ h).trans (b.addr _ h),
    fun _ h => (a.row _ h).trans (b.row _ h)⟩

theorem low (a : Front B E v n) (l : t≤n) : Front B E v t :=
  ⟨a.old,fun _ h => a.addr _ (h.trans l),fun _ h => a.row _ (h.trans l)⟩

theorem back (a : Front B E v n) (l : u<v) (s : ℕ) : Front B E u s :=
  ⟨fun _ m => a.old _ (m.trans l),fun _ _ => by rw [a.old _ l],
    fun _ _ => by rw [a.old _ l]⟩

theorem earlier (a : Front B E v (cell m i s)) (l : j < i) (z : t≤m+1) :
    Front B E v (cell m j t) :=
  a.low ((slot_lt l z).trans (wall_lt _ _ _)).le

theorem stamp (a : Front B E u (top m i)) : key m B u i=key m E u i :=
  congrArg (Mark.mk _ _) (Book.limit_congr a.old a.addr a.row)

theorem taken (B : Book) (u n : ℕ) : Front B (B.limit u n) u n :=
  ⟨fun _ l => (Book.low _ _ l).symm,fun _ l => by rw [Book.at_end,Page.at_trim _ l],
    fun _ l => by rw [Book.at_end,Page.row_trim _ l]⟩

theorem of_stamp (a : key m B u i=key m E u i) : Front B E u (top m i) := by
  have l := congrArg Mark.book a
  change B.limit u (top m i) = E.limit u (top m i) at l
  exact (taken B u _).trans (l.symm ▸ (taken E u (top m i)).symm)

end Front

theorem Increasing.span_room (e : Increasing i j f) (l : s≤m+1) (a : x≤cell m i s) :
    span m f x ≤ cell m j s := by
  have b : x≤peak m i := a.trans (cell_mono le_rfl l)
  rw [← e.agree.span _ b]
  have v := (span_strict (m:=m) e.extend).monotone a
  rwa [span_cell _ _ _ l,limit_now] at v

theorem Wire.source (e : Wire m B s u i v j f) (a : Front B E v (cell m j s)) :
    Front B E u (cell m i s) := by
  rcases e.levels.eq_or_lt with rfl|l
  · exact a.earlier (e.progress rfl) e.grade
  exact a.back l _

theorem Wire.swap (e : Wire m B s u i v j f) (a : Front B E v (cell m j s)) :
    Wire m E s u i v j f := by
  refine ⟨e.grade,e.inc,e.levels,e.horiz,?_⟩
  intro d
  have p := e.vert d
  unfold Live at *
  rwa [←a.old u d]

theorem horizontal.move (p : horizontal m B s u i j)
    (e : i<j) (l : s≤m) (a : Front B E u (cell m j s)) :
    horizontal m E s u i j := by
  unfold horizontal
  rw [←a.row _ le_rfl]
  apply Face.congr p
  · intro t h
    have b := slot_lt e (show s+1≤m+1 by omega)
    have c := wall_lt m j s
    unfold cell at *
    exact (a.addr _ (by omega)).symm
  intro t h
  exact (a.addr _ (by unfold cell;omega)).symm

theorem vertical.move (p : vertical m B s u i v j f)
    (e : u<v) (l : Wire m B s u i v j f) (a : Front B E v (cell m j s)) :
    vertical m E s u i v j f := by
  unfold vertical
  rw [←a.row _ le_rfl,←a.old u e]
  exact Face.congr p (fun _ _ => rfl) fun _ h => (a.addr _ (l.inc.span_room l.grade h.le)).symm

theorem Edge.move (e : Edge m B s u i v j f) (a : Front B E v (cell m j s)) :
    Edge m E s u i v j f := by
  induction e with
  | row w r _ ih =>
    refine .row (w.swap a) ?_ ?_
    · unfold Visible at *
      split
      · next d =>
        subst_vars
        rw [if_pos rfl] at r
        exact horizontal.move r (w.progress rfl) (w.horiz rfl).2.1 a
      next d =>
      rw [if_neg d] at r
      exact vertical.move r (lt_of_le_of_ne w.levels d) w a
    exact fun d _ l _ b => ih d _ l _ b (a.earlier (w.lower l) b)
  | comp _ e l r t => exact (r (e.wire.source a)).comp (t a) l
  | replace _ b ih => exact (ih a).replace b
  | shift _ e d p q => exact (p (e.wire.source a)).shift (q a) d

theorem Through.move (e : Through m B s u i v j f) (a : Front B E v (cell m j s)) :
    Through m E s u i v j f := fun _ b => (e _ b).move (a.low (cell_mono le_rfl b))

#print axioms Edge.move
end GapStudy.Station
