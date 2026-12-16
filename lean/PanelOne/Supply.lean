import PanelOne.Prior

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

/-- The low image before reflection, with the position and graph
equations delegated to the labels. -/
structure ImageSide (A : World) (k s t : A.N) : Prop where
  rows : raw A t=Q A k
  low : LowSide A k s t
  cl : hot A s (q A s (P A k)) → closed A t (rho A s (q A s (P A k))) (φ A k (q A s (P A k)))

theorem ImageSide_iff {A : World} {k s t : A.N} : ImageSide A k s t ↔
    (raw A t=Q A k) ∧
    (LowSide A k s t) ∧
    (hot A s (q A s (P A k)) → closed A t (rho A s (q A s (P A k))) (φ A k (q A s (P A k)))) := by
  constructor
  · intro t;exact ⟨t.rows,t.low,t.cl⟩
  rintro ⟨v0,v1,v2⟩
  exact ⟨v0,v1,v2⟩

theorem ImageSide_def {Γ : Context} {k s t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) :
    Def Γ (fun A ctx => ImageSide A (k A ctx) (s A ctx) (t A ctx)) := by
  simp only [ImageSide_iff]
  route_form

abbrev rootParent (A : World) (k s : A.N) := q A s (P A k)
abbrev endLow (A : World) (k s : A.N) := φ A k (rootParent A k s)
def provision (A : World) (k s t : A.N) :=
  trim A t (endLow A k s) (slot A t (endLow A k s)) (flag A t (endLow A k s))
    (fire A s (rootParent A k s)) (rho A s (rootParent A k s))

theorem rootParent_def {Γ : Context} {k s : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) :
    Term Γ (fun A ctx => rootParent A (k A ctx) (s A ctx)) := by
  unfold rootParent
  route_form

theorem endLow_def {Γ : Context} {k s : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) :
    Term Γ (fun A ctx => endLow A (k A ctx) (s A ctx)) := by
  unfold endLow
  route_form

theorem provision_def {Γ : Context} {k s t : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) :
    Term Γ (fun A ctx => provision A (k A ctx) (s A ctx) (t A ctx)) := by
  unfold provision
  route_form


structure Given (A : World) (k s t u : A.N) : Prop where
  smaller : Prune A t u
  canonical : Normalize A u
  supply : Supply A k s u
  icon : ∀ i, on A u i → Icon A t u i i

theorem Given_iff {A : World} {k s t u : A.N} : Given A k s t u ↔
    (Prune A t u) ∧
    (Normalize A u) ∧
    (Supply A k s u) ∧
    (∀ i, on A u i → Icon A t u i i) := by
  constructor
  · intro t;exact ⟨t.smaller,t.canonical,t.supply,t.icon⟩
  rintro ⟨v0,v1,v2,v3⟩
  exact ⟨v0,v1,v2,v3⟩

theorem Given_def {Γ : Context} {k s t u : Value Γ} (h0 : Term Γ k) (h1 : Term Γ s) (h2 : Term Γ t) (h3 : Term Γ u) :
    Def Γ (fun A ctx => Given A (k A ctx) (s A ctx) (t A ctx) (u A ctx)) := by
  simp only [Given_iff]
  route_form


theorem Gate.beforeCut (g : Gate A k s) (w : Route A s) (m : on A s i) (p : i<P A k) :
    φ A k i≤endLow A k s :=
  let e := w.stem.parent _ g.cut g.pos
  g.mono m e.left (w.stem.tight _ _ _ e m p)

theorem Common.pending (a : Common A s t b) (w : Route A s)
    (d : Ray A s r y b) (z : hot A t b) (h : r≤rho A t b) :
    Ray A t r y b := by
  have l := (w.link _ d.active.1 d.active.2.1).pLt
  have t0 := a.rows _ ((zero_bound _ _).trans_lt l) le_rfl
  apply ray_iff.mpr
  refine ⟨(a.marked _ le_rfl).mp d.active.1,z,h,?_⟩
  rcases d.cases w with g|⟨_,u⟩
  · left;rw [e,←t0];exact g
  right;rw [p,←t0];exact a.agree.ray w u l

structure ReadyCut (A : World) (k s t u : A.N) : Prop where
  small : Prune A t u
  norm : Normalize A u
  atEnd : tip A u=endLow A k s
  last : Endpoint A u (endLow A k s) (slot A t (endLow A k s)) (flag A t (endLow A k s))
    (fire A s (rootParent A k s)) (rho A s (rootParent A k s))

theorem ImageSide.trimmed (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (r : Route A t) : ReadyCut A k s t (provision A k s t) := by
  have e := w.stem.parent _ g.cut g.pos
  have z := (p.low.point _ e.left e.lt).marked
  have a := trim_correct r.stem z (slot A t (endLow A k s)) (flag A t (endLow A k s))
    (fire A s (rootParent A k s)) (rho A s (rootParent A k s))
  refine ⟨a.prune z (.inl (endpoint_flag a.endAt)) ?_,a.canon,a.tip,a.endAt⟩
  intro h
  have u := a.endAt.hot.mp h
  rw [a.endAt.rho u]
  exact ⟨(Ray.active (p.cl u)).2.1,p.cl u⟩

namespace ReadyCut
variable (cut0 : ReadyCut A k s t u)
include cut0

theorem icon (a : on A t i) (l : i≤endLow A k s) : Icon A t u i i := by
  rcases l.eq_or_lt with eq|l
  · subst i
    exact ⟨cut0.last.marked,cut0.last.slot,cut0.last.start⟩
  have b := cut0.small.common.before i (l.trans_eq cut0.atEnd.symm)
  exact ⟨b.on.mp a,(b.slot a).symm,(b.start a).symm⟩

theorem point (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (a : on A s i) (l : i<P A k) :
    Icon A s u i (φ A k i) := by
  have z := p.low.point _ a l
  have b := cut0.icon z.marked (g.beforeCut w a l)
  exact ⟨b.marked,b.slot.trans z.slot,b.start.trans z.start⟩

theorem leg (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (v : Route A t) (m : on A s j) (d : 0<j) (h : j<P A k) :
    Leg A k s u j := by
  have z := p.low.leg _ m d h
  have l := g.beforeCut w m h
  have e0 := w.stem.parent _ m d
  have y := arc_exists _ _ _ _ v.stem (p.low.point _ e0.left (e0.lt.trans h)).marked
    (p.low.point _ m h).marked (g.strict e0.left m e0.lt)
  have b : (1:A.N) ≤ midLen A k s t j+1 := by
    have t := add_le_add_left (zero_bound A (midLen A k s t j)) 1
    rwa [zero_add] at t
  have c := cut0.icon y.head.right ((y.le v.stem b).trans l)
  have eq : part A k s u j 1=part A k s t j 1 := by
    unfold part mid;rw [cut0.small.raw]
  refine ⟨?_,?_,?_⟩
  · rw [eq,c.slot];exact z.first
  · intro a i n x y
    have t0 := cut0.small.sub n
    exact mt (cut0.icon t0 (y.trans l)).start.mp (z.cont a i t0 x y)
  rw [eq];exact z.fixed

theorem relay (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (v : Route A t) (m : on A s i) (l : i<P A k) (h : hot A s i) :
    Rejoin A k s u i := by
  have d := w.stem.parent _ g.cut g.pos
  have f := p.low.relay _ m l h
  rcases (w.stem.tight _ _ _ d m l).eq_or_lt with eq|b
  · subst i
    have e := cut0.small.common
    rw [cut0.atEnd] at e
    exact e.pending v f (cut0.last.hot.mpr h) (cut0.last.rho h).ge
  exact cut0.small.common.agree.ray v f ((g.strict m d.left b).trans_eq cut0.atEnd.symm)

theorem given (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (v : Route A t) : Given A k s t u := by
  have h : hot A u (endLow A k s) ↔ hot A s (rootParent A k s) := cut0.last.hot
  exact ⟨cut0.small,cut0.norm,⟨⟨fun _ => cut0.point p g w,fun _ => cut0.leg p g w v,
    fun _ => cut0.relay p g w v⟩,cut0.small.raw.trans p.rows,cut0.atEnd,by rw [cut0.atEnd];exact h,
      by rw [cut0.atEnd];exact fun t => cut0.last.rho (h.mp t)⟩,
    fun _ n => cut0.icon (cut0.small.sub n) ((cut0.small.bounds _ n).trans_eq cut0.atEnd)⟩

end ReadyCut

theorem ImageSide.supply (p : ImageSide A k s t) (g : Gate A k s)
    (w : Route A s) (v : Route A t) : Given A k s t (provision A k s t) :=
  (p.trimmed g w v).given p g w v

#print axioms ImageSide.supply

end
end GapStudy.ThreeSort.Local.Arith.Moves
