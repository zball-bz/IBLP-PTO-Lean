import PanelTack.Route

namespace GapStudy.ThreeSort.Local.Arith.Moves
open OneY.PairPTO.ACA
noncomputable section

/-! If the cut is at the newly attached point, the supplier itself
is the image of the old board. Otherwise use the reply on that old board. -/
variable {A : World} {s t u v w x y z i j k b r l n m : A.N}

structure Receipt (A : World) (s k t : A.N) : Prop where
  realize : Reach A (X A k)
  pos : 0<P A k
  src : Live A s
  out : Live A t
  sub : initial A (raw A s) (drop A (X A k))
  domain : ∀ i, on A s i → CanSend A (ctrl A k) i
  cap : P A k≤nxt A s
  hotBelow : ∀ i, on A s i → hot A s i → i<P A k → e A s i<base A k ∧ rho A s i<base A k
  old : P A k<nxt A s → Reply A s k t
  root : P A k=nxt A s → LowSide A k s t ∧ raw A t=Q A k ∧ tip A t=φ A k (tip A s) ∧ (hot A t (tip A t) ↔ hot A s (tip A s)) ∧ (hot A t (tip A t) → rho A t (tip A t)=rho A s (tip A s))

theorem Receipt_iff {A : World} {s k t : A.N} : Receipt A s k t ↔
    (Reach A (X A k)) ∧
    (0<P A k) ∧
    (Live A s) ∧
    (Live A t) ∧
    (initial A (raw A s) (drop A (X A k))) ∧
    (∀ i, on A s i → CanSend A (ctrl A k) i) ∧
    (P A k≤nxt A s) ∧
    (∀ i, on A s i → hot A s i → i<P A k → e A s i<base A k ∧ rho A s i<base A k) ∧
    (P A k<nxt A s → Reply A s k t) ∧
    (P A k=nxt A s → LowSide A k s t ∧ raw A t=Q A k ∧ tip A t=φ A k (tip A s) ∧ (hot A t (tip A t) ↔ hot A s (tip A s)) ∧ (hot A t (tip A t) → rho A t (tip A t)=rho A s (tip A s))) := by
  constructor
  · intro t;exact ⟨t.realize,t.pos,t.src,t.out,t.sub,t.domain,t.cap,t.hotBelow,t.old,t.root⟩
  rintro ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩
  exact ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8,v9⟩

theorem Receipt_def {Γ : Context} {s k t : Value Γ} (h0 : Term Γ s) (h1 : Term Γ k) (h2 : Term Γ t) :
    Def Γ (fun A ctx => Receipt A (s A ctx) (k A ctx) (t A ctx)) := by
  simp only [Receipt_iff]
  route_form

namespace Tack
variable (d : Tack A s t) (w0 : Route A s) (g : Gate A k t) (c : Supply A k t u)
include d g
theorem gate (w : Stem A s) (l : P A k<nxt A s) : Gate A k s := by
  refine ⟨g.realize,g.pos,initial_trans _ _ _ _ d.sub g.sub,(d.early.before _ l).on.mpr g.cut,
    fun _ a => g.domain _ (d.inOld w a),(d.early.before _ (g.le.trans_lt l)).on.mpr g.first,?_,?_⟩
  · intro i m a b f
    exact g.shut i (d.inOld w m) a b (((d.node w m).start m).mp f)
  intro i m a b q
  exact g.marked i (d.inOld w m) a b (((d.node w m).hot m).mp q)

include w0 c
omit g in
theorem low : LowSide A k s u := by
  have w := w0.stem
  constructor
  · intro i n l
    have f := d.node w n
    have z := c.low.point _ (f.on.mp n) l
    exact ⟨z.marked,z.slot.trans (f.slot n).symm,z.start.trans (f.start n).symm⟩
  · intro i n h l
    have f := d.node w n
    have z := c.low.leg _ (f.on.mp n) h l
    rw [Leg_iff] at z ⊢
    unfold part mid at z ⊢
    rw [d.early.q h (w.below n),←f.slot n,←f.start n] at z
    exact z
  intro i n l h
  have f := d.node w n
  have z := c.low.relay _ (f.on.mp n) l ((f.hot n).mp h)
  have a := (zero_bound _ _).trans_lt (w0.link _ n h).pLt
  rw [Rejoin,←f.rho n h,d.early.e a (w.below n)] at z
  exact z

theorem query (l : P A k<nxt A s) : Gate A k s ∧ Supply A k s u := by
  have w := w0.stem
  have h := d.gate g w l
  have e := w.parent _ h.cut h.pos
  have f := d.node w e.left
  have a := d.early.q g.pos l
  have z := c.pending
  rw [a] at z
  refine ⟨h,d.low w0 c,c.raw,c.endAt.trans (congrArg _ a),z.trans (f.hot e.left).symm,?_⟩
  intro n
  have y := c.dest n
  rw [a] at y
  exact y.trans (f.symm.rho (f.on.mp e.left) (z.mp n))

omit w0 c in
theorem prior (w : Live A s) (r : Route A t) (z : Live A v)
    (l : P A k≤nxt A s)
    (old : P A k<nxt A s → Reply A s k v)
    (root : P A k=nxt A s → Supply A k t v) : Receipt A s k v := by
  have a := w.1.stem
  refine ⟨g.realize,g.pos,w,z,initial_trans _ _ _ _ d.sub g.sub,
    fun _ m => g.domain _ (d.inOld a m),l,?_,old,?_⟩
  · intro i m f p
    have y := d.node a m
    have u := g.hotBelow r (d.inOld a m) ((y.hot m).mp f) p
    have o := (zero_bound _ _).trans_lt (w.1.link _ m f).pLt
    rwa [d.early.e o (a.below m),←y.rho m f] at u
  intro e
  have u := root e
  have q : Moves.q A t (P A k)=tip A s := by rw [e];exact d.last.qeq
  have m := d.node a a.top
  have g0 := u.pending
  rw [q] at g0
  refine ⟨d.low w.1 u,u.raw,u.endAt.trans (congrArg _ q),g0.trans (m.hot a.top).symm,?_⟩
  intro h
  have z := u.dest h
  rw [q] at z
  exact z.trans (m.symm.rho (m.on.mp a.top) (g0.mp h))

#print axioms query
#print axioms prior
end Tack

end
end GapStudy.ThreeSort.Local.Arith.Moves
