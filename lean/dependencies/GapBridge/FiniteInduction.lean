import GapBridge.FiniteRegister

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompFee, CompDebit, CompOrd.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Dynamic payment on a single ordinal block. The recursive branch
may reset its slot counter on a strictly earlier block. A new slot
price is always computed in the actual target diagram. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {p : Prices.Price K X}

def fee (T : Setup K r m D X) (w : T.State) (x : X) (n : ℕ) :=
  T.dyn w r (fun _ => x) n

theorem present_ord (o : a ∈ w.ord) : Present w w.b (fun _ : Fin (K+1) => a) :=
  fun _ => ⟨o,w.below _ (World.ordinal o).mem⟩

theorem above_fee (o : a ∈ w.ord) (n : ℕ) : T.Above (T.fee w a n) :=
  T.shift_high w _ (present_ord o) _

theorem fee_supported (o : a ∈ w.ord) (n : ℕ) : T.inWorld w (T.fee w a n) :=
  (dyn_fits (T:=T) (present_ord o) (fun _ _ _ => le_rfl) w.boundary _ _).2

theorem fee_moved (e : World.Embed T.W w w.b u f)
    (o : a ∈ w.ord) (l : T.fee w a n < p) : T.fee u (f a) n < p := by
  change T.dyn u _ (f ∘ fun _ => a) _ < _
  rw [dyn_map e _ _ (present_ord o)]
  apply Prices.earlier.mpr
  have eq := Prices.earlier.mp l
  obtain ⟨v,he⟩ := Allocation.Supported.template (fee_supported o n)
  change Earlier _ (move f (ofLex (T.fee w a n)).2) _ _
  rw [← he,move_eval]
  rw [← he] at eq
  exact earlier_move (f:=fun i => (w.points.orderIsoOfFin rfl i).val)
    (fun i => e.le _ (by rw [World.below_iff]; exact (w.points.orderIsoOfFin rfl i).2)) v eq

theorem fee_less (o : a ∈ w.ord) (l : n+1 ≤ Prices.width D) :
    T.fee w a n < T.fee w a (n+1) :=
  T.dyn_lt w _ _ (present_ord o) (Nat.lt_succ_self _) l

theorem fee_fit (o : a ∈ w.ord) (h : w.Site x) (l : a < x) (n : ℕ) :
    FitsAt (T.fee w a n) x :=
  (dyn_fits (T:=T) (k:=fun _ => a) (fun _ => ⟨o,l⟩)
    (fun _ _ _ => le_rfl) h.toCut _ _).1

theorem fee_bound (o : a ∈ w.ord) (l : n+1 ≤ Prices.width D)
    (h : T.Edge (T.fee w a (n+1)) x w.b) : a < x := by
  have ub : w.slot a (Prices.Grid.index D (n+1)) ≤ x := by
    apply h.fit.2 (Fin.last K)
    simp [fee,dyn]
  have lt : (0 : Fin (Prices.width D+1)) < Prices.Grid.index D (n+1) := by
    change 0 < min (n+1) (Prices.width D)
    omega
  exact (w.first _ o).symm.trans_lt (((w.inside _ o) lt).trans_le ub)

theorem fee_earlier (o : a ∈ w.ord) (s : b ∈ w.ord) (l : b < a) (n k : ℕ) :
    T.fee w b n < T.fee w a k := by
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨rfl,0,
    fun i h => (Fin.not_lt_zero i h).elim,WithTop.coe_lt_coe.mpr ?_⟩)
  apply lt_of_lt_of_le (w.across _ s _ o l _)
  exact (w.first _ o).symm.trans_le ((w.inside _ o).monotone (Fin.zero_le _))

theorem spawn_fee (pay : T.Pay w p) (o : a ∈ w.ord) (l : T.fee w a n < p) (i : ℕ) :
    ∃ u f x, T.Spawn w u f p (T.fee u (f a) n) x ∧ T.anchor i ∈ u.points := by
  obtain ⟨_,f,u,x,q,inc,_⟩ := T.spawn pay {T.anchor i}
    (fun _ h => (Finset.mem_singleton.mp h).trans_le (T.A.below _).le)
    (fun _ f => relabel f (T.fee w a n)) (by
      intro u f e _
      change relabel f (T.dyn w r (fun _ => a) n) < _ ∧
        FitsAt (relabel f (T.dyn w r (fun _ => a) n)) _ ∧
        T.inWorld u (relabel f (T.dyn w r (fun _ => a) n))
      rw [← dyn_map e.toEmbed _ _ (present_ord o)]
      exact ⟨fee_moved e.toEmbed o l,dyn_fits
        (present_ord (e.ord _ o (w.below _ (World.ordinal o).mem)))
        (fun _ _ _ => le_rfl) u.boundary _ _⟩)
  have eq : T.fee u (f a) n = relabel f (T.fee w a n) :=
    dyn_map q.toEmbed _ _ (present_ord o)
  exact ⟨u,f,x,eq.symm ▸ q,inc (Finset.mem_singleton_self _)⟩

theorem Spawn.feeBody (s : T.Spawn w u f p (T.fee u (f a) n) x)
    (o : a ∈ w.ord) (e : World.Future T.W u x z g) :
    T.Flow w z (g ∘ f) p ∧ T.Pay z (T.fee z (g (f a)) n) := by
  have l : Present u x (fun _ : Fin (K+1) => f a) := fun _ =>
    ⟨s.ord _ o (w.below _ (World.ordinal o).mem),s.after _ (World.ordinal o).mem⟩
  have eq : T.fee z (g (f a)) n = relabel g (T.fee u (f a) n) :=
    dyn_map e.toEmbed _ _ l
  rw [eq]
  exact s.stored _ _ e

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! At a losing endpoint, dynamic transfers keep a smaller slot of
the current ordinal available for both uses of the installed record. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {v : Store K r m X} {d : Bool} {p q : F K r m} {s : Kind}

structure Path (T : Setup K r m D X) (w u : T.State) (f : X → X) :
    Prop extends World.Embed T.W w w.b u f where
  val : ∀ {v d p}, Ready w w.b v → T.data.has w d v p → T.data.has u d (Store.map f v) p

theorem Path.trans (h : T.Path w u f) (l : T.Path u z g) : T.Path w z (g ∘ f) :=
  ⟨h.toEmbed.follow l.toEmbed,fun ok val => by
    rw [← Store.compose]
    exact l.val (h.ready ok) (h.val ok val)⟩

theorem Path.name (h : T.Path w u f) {y : Arg (Real K r m X) X s}
    (l : Live w w.b s y) : Live u u.b s (next f s y) :=
  h.live le_rfl (fun _ m lt => u.below _ (h.sites _ m lt).mem) l

omit [WellFoundedLT X] in
theorem path_ord (h : World.Embed T.W w w.b u f) (o : a ∈ w.ord) : f a ∈ u.ord :=
  h.ord _ o (w.below _ (World.ordinal o).mem)

theorem Flow.path {price : Prices.Price K X} (h : T.Flow w u f price)
    (l : T.Above price) : T.Path w u f :=
  ⟨h.toEmbed,fun ok val => (h.push l).has ok val⟩

structure Debit (T : Setup K r m D X) (n : ℕ) (w : T.State) (a : X) : Prop where
  ord : a ∈ w.ord
  pay : T.Pay w (T.fee w a (n+1))
  room : n+1 ≤ Prices.width D
  loss : ¬T.Win w

namespace Debit

omit [WellFoundedLT X] in
theorem lower (h : T.Debit n w a) (l : j ≤ n) : T.Debit j w a := by
  refine ⟨h.ord,?_,le_trans (Nat.succ_le_succ l) h.room,h.loss⟩
  obtain ⟨x,s,e⟩ := h.pay
  have lt := fee_bound h.ord h.room e
  rcases l.lt_or_eq with l|rfl
  · exact ⟨x,s,e.less (T.dyn_lt _ _ _ (present_ord h.ord) (Nat.succ_lt_succ l) h.room)
      (fee_fit h.ord s lt _)⟩
  exact ⟨x,s,e⟩

omit [WellFoundedLT X] in
theorem reset (h : T.Debit n w a) (o : b ∈ w.ord) (l : b < a)
    (r : j+1 ≤ Prices.width D) : T.Debit j w b := by
  obtain ⟨x,s,e⟩ := h.pay
  exact ⟨o,⟨x,s,e.less (fee_earlier h.ord o l _ _)
    (fee_fit o s (l.trans (fee_bound h.ord h.room e)) _)⟩,r,h.loss⟩

theorem create (h : T.Debit (n+1) w a) (d : Bool) (t : Tag K r m X)
    (live : ∀ u f x, T.Spawn w u f (T.fee w a (n+1+1)) (T.fee u (f a) (n+1)) x →
      T.Physical u x (t.map f))
    (done : ∀ u f, T.Win u → T.Consume u (T.Holds u) d (t.map f))
    (body : ∀ u f, T.Path w u f → T.Debit n u (f a) →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, T.Flow w u f (T.fee w a (n+1+1)) → T.Debit n u (f a) →
      T.Holds u d (t.map f) → T.Win u) : False := by
  obtain ⟨u,f,x,e,key⟩ := spawn_fee h.pay h.ord (fee_less h.ord h.room) (extra d t)
  have cont {u : T.State} {f} (l : T.Flow w u f (T.fee w a (n+1+1)))
      (r : T.Pay u (T.fee u (f a) (n+1))) (no : ¬T.Win u) : T.Debit n u (f a) :=
    ⟨path_ord l.toEmbed h.ord,r,Nat.le_of_succ_le h.room,no⟩
  apply h.loss
  apply e.raise
  by_contra no
  apply no
  apply next u f e.toFlow (cont e.toFlow e.pay no)
  apply e.install (above_fee (path_ord e.toEmbed h.ord) _) (live _ _ _ e) key
  intro z g b
  obtain ⟨l,r⟩ := e.feeBody h.ord b
  by_cases y : T.Win z
  · exact done _ _ y
  exact body z _ (l.path (above_fee h.ord _)) (cont l r y)


theorem unit (h : T.Debit (n+1) w a) (k : T.Holds w false .unit) : False := by
  apply h.create true .unit (fun _ _ _ _ => trivial)
    (fun _ _ _ => trivial) (fun _ _ _ _ => trivial)
  intro u f b _ val
  exact (b.all k (above_fee h.ord _)).send val (T.fixed_lt _ (show tick true < tick false by decide))

theorem build (h : T.Debit (n+1) w a) (ok : Ready w w.b v) (d : Bool) (p : F K r m)
    (call : Callable d p)
    (code : ∀ u f, T.Path w u f → T.Debit n u (f a) →
      T.data.demand u d (Store.map f v) p → T.Win u) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f a) ∧ T.data.has u d (Store.map f v) p := by
  by_contra no
  apply h.create d (label .outer v p) (fun _ _ _ s => s.ready (M:=.outer) ok trivial _)
  · intro u f win
    cases d with
    | false => exact fun _ => win
    | true =>
      cases p with
      | atom => exact False.elim call
      | imp => exact fun _ _ => win
      | all => exact fun _ _ _ => win
  · intro u f path low
    rw [← path.toEmbed.label (M:=.outer) trivial ok]
    have val := code u f path low
    cases d with
    | false => exact val
    | true =>
      cases p with
      | atom => exact False.elim call
      | imp => exact fun a b => val ⟨a,b⟩
      | all => exact fun a b c => val ⟨a,b,c⟩
  · intro u f flow pay val
    rw [← flow.toEmbed.label (M:=.outer) trivial ok] at val
    exact (no ⟨_,_,flow.path (above_fee h.ord _),pay,val⟩).elim

theorem opened (a : T.Debit (n+1) w x) (ok : Ready w w.b v) (call : Callable true p)
    (k : T.data.has w false v p) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧ T.data.demand u true (Store.map f v) p := by
  by_contra h
  obtain ⟨u,f,b,l,v⟩ := a.build ok true p call
    (fun _ _ b l d => (h ⟨_,_,b,l,d⟩).elim)
  exact l.loss (T.rules.invoke (b.ready ok) (b.val ok k) v)

theorem arrow (a : T.Debit (n+2) w x) (ok : Ready w w.b v) (h : T.data.has w true v (p.imp q)) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u true (Store.map f v) q) := by
  by_contra no
  obtain ⟨u,f,b,l,y⟩ := a.build ok false p trivial (by
    intro u f b l arg
    have r : T.data.has u true (Store.map f v) p := arg
    obtain ⟨t,g,d,z,k⟩ := l.build (b.ready ok) false q trivial (by
      intro t g d z e
      change T.data.has t true (Store.map g (Store.map f v)) q at e
      rw [Store.compose] at e
      exact (no ⟨_,_,b.trans d,z,.inr e⟩).elim)
    exact z.loss (T.rules.invoke (d.ready (b.ready ok))
      (d.val (b.ready ok) (b.val ok h)) ⟨d.val (b.ready ok) r,k⟩) |>.elim)
  exact no ⟨u,f,b,l.lower (Nat.le_succ _),.inl y⟩

theorem inst (a : T.Debit (n+1) w x) (ok : Ready w w.b v) (h : T.data.has w true v (.all s i p))
    {y : Arg (Real K r m X) X s} (l : Live w w.b s y) :
    ∃ u f, T.Path w u f ∧ T.Debit n u (f x) ∧ T.data.has u true (Store.map f (put v s i y)) p := by
  by_contra no
  obtain ⟨u,f,b,q,k⟩ := a.build (ok.write l i) false p trivial (by
    intro u f b q val
    exact (no ⟨_,_,b,q,val⟩).elim)
  rw [Store.write] at k
  exact q.loss (T.rules.invoke (b.ready ok) (b.val ok h) ⟨_,b.name l,k⟩)

end Debit
end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Realization of ordinal induction. The smaller ordinal appears
only after a negative universal is opened. Keep its moved physical
address as the new measure, and reset the reserve on that block. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u z : T.State} {a b x : X} {f g : X → X}
  {v : Store K r m X} {d : Bool} {p q : F K r m}

abbrev ante (i j : ℕ) (p : F K r m) :=
  F.all .ord i (.imp (.atom (.below i j)) p)
abbrev post (i j : ℕ) (p : F K r m) :=
  F.all .ord i (.imp (.atom (.same i j)) p)
abbrev progress (i j : ℕ) (p : F K r m) :=
  F.all .ord j ((ante i j p).imp (post i j p))

theorem sameCase (l : T.Debit 4 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v)
    (h : T.data.has w true (put v .ord j a) (post i j p))
    (t : T.data.has w false (put v .ord i a) p) : False := by
  have b := ok.write (s:=.ord) (z:=a) (name l.ord) j
  have b' := b.write (s:=.ord) (z:=a) (name l.ord) i
  obtain ⟨u,f,r,y,k⟩ := l.inst (s:=.ord) (y:=a) b h (name l.ord)
  obtain ⟨z,g,e,o,q|q⟩ := y.arrow (r.ready b') k
  · apply o.unit
    change T.Holds z false (.bit _) at q
    rw [Store.compose,Tag.bit_eq] at q
    · exact q
    · simp [Store.map,ren,Ren.act,put,ne.symm]
  · have val : T.data.has w false (put (put v .ord j a) .ord i a) p :=
      Holds.cast t ((ignore_y free v i a a).symm.label _)
    exact o.loss (Holds.ordinary (e.val (r.ready b') (r.val b' val)) q)

theorem smallerCase (l : T.Debit 4 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v)
    (t : T.data.has w false (put v .ord j a) (ante i j p)) :
    ∃ u f x, T.Path w u f ∧ T.Debit 7 u x ∧ x < a ∧
      T.data.has u false (put (Store.map f v) .ord i x) p := by
  have b := ok.write (s:=.ord) (z:=a) (name l.ord) j
  obtain ⟨u,f,r,y,x,ox,k⟩ := l.opened (p:=ante i j p) b trivial t
  obtain ⟨z,g,e,o,q⟩ := y.opened (p:=.imp (.atom (.below i j)) p)
    ((r.ready b).write (s:=.ord) (z:=x) ox i) trivial k
  simp only [Store.write,next,Store.compose] at q
  have d : g x < g (f a) := by
    by_contra no
    apply o.loss
    have pos := q.1
    change T.Holds z true (.bit _) at pos
    rw [Tag.bit_ne] at pos
    · exact pos.finish
    · simpa [put,ne.symm] using no
  have lt : g x < a := d.trans_le ((r.trans e).le _ (by
    rw [World.below_iff]
    exact (World.ordinal l.ord).mem))
  have room : 7+1 ≤ Prices.width D := by
    have := T.space
    unfold Prices.width
    omega
  exact ⟨z,_,_,r.trans e,o.reset (path_ord e.toEmbed ox.1) d room,lt,
    Holds.cast q.2 ((ignore_y free _ i (g x) (g (f a))).label _)⟩

theorem ordinalLoop (l : T.Debit 7 w a) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v) (h : T.data.has w true v (progress i j p))
    (t : T.data.has w false (put v .ord i a) p) : False := by
  have wf : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
  induction a using wf.induction generalizing w v with
  | h a ih =>
    obtain ⟨u,f,b,d,q⟩ := l.inst (s:=.ord) (y:=a) ok h (name l.ord)
    obtain ⟨z,g,e,o,y⟩ := d.arrow (b.ready (ok.write (s:=.ord) (z:=a) (name l.ord) j)) q
    rw [Store.compose,Store.write] at y
    have step := b.trans e
    have r := step.ready ok
    rcases y with y|y
    · obtain ⟨_,s,x,path,low,lt,k⟩ := smallerCase o ne free r y
      have m : x < a := lt.trans_le (step.le _ (by
        rw [World.below_iff]
        exact (World.ordinal l.ord).mem))
      exact ih x m low (path.ready r) (path.val r (step.val ok h)) k
    · have v := step.val (ok.write (s:=.ord) (z:=a) (name l.ord) i) t
      rw [Store.write] at v
      exact sameCase o ne free r y v

theorem ordInd (T : Setup K r m D X) (more : r<T.last) (i j) (p : F K r m) (ne : i ≠ j)
    (free : ¬p.free .ord j) : T.data.supplies (F.induction i j p) := by
  refine ⟨2,?_⟩
  intro w v pay ok h
  by_contra no
  have l : T.Loss 2 w := ⟨pay,no⟩
  obtain ⟨u,f,b,y,q⟩ := l.opened (p:=F.induction i j p) ok trivial h
  obtain ⟨z,g,e,o,x,lx,k⟩ := y.opened (p:=.all .ord i p) (b.ready ok) trivial q.2
  have lower : T.fee z x (7+1) < T.ordBudget 0 :=
    Prod.Lex.lt_iff.mpr (.inl (show r<T.lane (r+2) by rw [lane,if_pos (by omega)];exact more))
  obtain ⟨s,a,c,step,_⟩ := spawn_fee o.pay lx.1 lower 0
  apply o.loss
  apply step.raise
  by_contra nod
  have room : 7+1 ≤ Prices.width D := by
    have := T.space
    unfold Prices.width
    omega
  have low : T.Debit 7 s (a x) := ⟨path_ord step.toEmbed lx.1,step.pay,room,nod⟩
  have ready := e.ready (b.ready ok)
  have path := step.path (T.fixed_high _ _ (by omega))
  have val := path.val (ready.write (s:=.ord) (z:=x) lx i) k
  rw [Store.write] at val
  exact ordinalLoop low ne free (path.ready ready)
    (path.val ready (routeVal e (b.ready ok) q.1)) val

#print axioms ordInd
end OmegaY.PTO.Gap.Comp.Compact.Setup
