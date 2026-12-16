import GapBridge.FiniteStandard

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompOverlay, CompTransfer, CompTicket, CompScript, CompCompre, CompBound.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Retaining both copies. A record below the cut is fixed when
present in the old prefix. Every new record belongs to the region
before the cut. At a later closure we may restrict the resulting
world to the prefix of that closure. -/
namespace OmegaY.PTO.Gap.Comp.Compact.World
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : OpenBands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}
  {w u v : World L X sep} {f g : X → X} {a y z : X}

theorem restrict (W : OpenBands k r X) (s : w.Site x) :
    ∃ u, Future W w x u id ∧ w.tickets = u.tickets ∧ u.b = x := by
  let u : World L X sep := {
    b := x
    points := w.low x
    ord := w.ord.filter (· < x)
    slot := w.slot
    tickets := w.tickets
    middle := mem_low.mpr ⟨w.middle,s.high⟩
    below := fun _ h => (mem_low.mp h).2
    first := fun _ h => w.first _ (Finset.mem_filter.mp h).1
    inside := fun _ h => w.inside _ (Finset.mem_filter.mp h).1
    active := by
      intro a h j
      obtain ⟨h,l⟩ := Finset.mem_filter.mp h
      exact mem_low.mpr ⟨w.active a h j,s.whole _ h l j⟩
    high := fun _ h => w.high _ (Finset.mem_filter.mp h).1
    across := fun _ h _ g => w.across _ (Finset.mem_filter.mp h).1 _
      (Finset.mem_filter.mp g).1 }
  refine ⟨u,⟨⟨s.toCut,Set.Subset.rfl,fun _ h => h,fun _ _ _ _ l => l,fun _ _ => le_rfl,
    fun _ _ _ => rfl,?_,fun _ h l => Finset.mem_filter.mpr ⟨h,l⟩,
    fun _ _ _ => rfl,?_⟩,le_rfl,?_⟩,rfl,rfl⟩
  · intro y h l
    exact ⟨⟨h.high,fun _ b => h.whole _ (Finset.mem_filter.mp b).1⟩,mem_low.mpr ⟨h.mem,l⟩⟩
  · intro j t a z _ _ _ h
    rwa [move_id]
  · intro j t a _ _ h
    rwa [move_id]

theorem overlay (h : Copy W w u f c i q) (s : w.Site c) :
    ∃ v, Rebase W w v id ∧ v.b = w.b ∧ Embed W u u.b v id := by
  let slot := fun a => if a < c then u.slot a else w.slot a
  have lt (z) (hz : z ∈ u.points) : z < c := (u.below _ hz).trans_eq h.endpoint
  have oa (z) (hz : z ∈ u.ord) : z < c := lt _ (ordinal hz).mem
  have op (z) (hz : z ∈ w.ord) (l : z < c) : z ∈ u.ord := by
    rw [← h.fixed z (ordinal hz).mem l]
    exact h.ord _ hz (w.below _ (ordinal hz).mem)
  have us (z) (hz : z ∈ u.ord) : slot z = u.slot z := if_pos (oa z hz)
  have ws (z) (hz : z ∈ w.ord) : slot z = w.slot z := by
    by_cases l : z < c
    · rw [us _ (op z hz l)]
      have a := h.slots z hz (w.below _ (ordinal hz).mem)
      rw [h.fixed z (ordinal hz).mem l] at a
      exact a.trans (funext fun j => h.fixed _ (w.active _ hz j) (s.whole _ hz l j))
    exact if_neg l
  let v : World L X sep := {
    b := w.b
    points := w.points ∪ u.points
    ord := w.ord ∪ u.ord
    slot := slot
    tickets := w.tickets
    middle := Finset.mem_union_left _ w.middle
    below := fun y a => (Finset.mem_union.mp a).elim (w.below _)
      (fun b => (lt y b).trans (w.below _ s.mem))
    first := by
      intro z hz
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l,w.first _ l]
      rw [us _ l,u.first _ l]
    inside := by
      intro z hz
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l]; exact w.inside _ l
      rw [us _ l]; exact u.inside _ l
    active := by
      intro z hz j
      rcases Finset.mem_union.mp hz with l|l
      · rw [ws _ l]; exact Finset.mem_union_left _ (w.active _ l j)
      rw [us _ l]; exact Finset.mem_union_right _ (u.active _ l j)
    high := fun _ h => (Finset.mem_union.mp h).elim (w.high _) (u.high _)
    across := by
      intro z hz a ha l j
      rcases Finset.mem_union.mp hz with b|b <;> rcases Finset.mem_union.mp ha with d|d
      · rw [ws _ b]; exact w.across _ b _ d l j
      · have zu := op _ b (l.trans (oa _ d))
        rw [us _ zu]; exact u.across _ zu _ d l j
      · rw [us _ b]
        rcases lt_or_ge a c with p|p
        · exact u.across _ b _ (op _ d p) l j
        exact (lt _ (u.active _ b j)).trans_le p
      · rw [us _ b]; exact u.across _ b _ d l j }
  have newer (x) (hx : u.Site x) : v.Site x := by
    refine ⟨⟨hx.high,?_⟩,Finset.mem_union_right _ hx.mem⟩
    intro z hz l j
    have source : z ∈ u.ord :=
      (Finset.mem_union.mp hz).elim (fun b => op _ b (l.trans (lt _ hx.mem))) id
    change slot z j < x
    rw [us _ source]
    exact hx.whole _ source l j
  have older (x) (hx : w.Site x) : v.Site x := by
    rcases lt_or_ge x c with l|l
    · have h' := h.site hx
      rw [h.fixed x hx.mem l] at h'
      exact newer x h'
    refine ⟨⟨hx.high,?_⟩,Finset.mem_union_left _ hx.mem⟩
    intro z hz p j
    change slot z j < x
    rcases Finset.mem_union.mp hz with b|b
    · rw [ws _ b]; exact hx.whole _ b p j
    rw [us _ b]
    exact (lt _ (u.active _ b j)).trans_le l
  refine ⟨v,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => Finset.mem_union_left _ (lower h),
    fun _ _ _ _ l => l,fun _ _ => le_rfl,fun _ _ _ => rfl,fun x hx _ => older x hx,
    fun _ h _ => Finset.mem_union_left _ h,fun _ h _ => ws _ h,?_⟩,rfl,le_rfl⟩,rfl,
    ⟨u.boundary,h.eq.ge,fun _ h => Finset.mem_union_right _ (lower h),
    fun _ _ _ _ l => l,fun _ _ => le_rfl,fun _ _ _ => rfl,fun x hx _ => newer x hx,
    fun _ h _ => Finset.mem_union_right _ h,fun _ h _ => us _ h,?_⟩⟩
  · intro j t a z _ _ _ e
    rwa [move_id]
  · intro j t a z _ _ _ e
    rwa [move_id]

end OmegaY.PTO.Gap.Comp.Compact.World

/-! A guarded copy retains the old state and makes a second set of
ordinary public values and names accessible before the guarding block.
The public key need not be fixed: transitivity uses its moved price. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f g : X → X}
  {p : F K r m} {d : Bool} {v : Store K r m X}

structure Mark (T : Setup K r m D X) (w : T.State) (c : X) (p : F K r m) :
    Prop extends World.Site w c where
  edge : T.Edge (T.guard p) c w.b
  key : T.inWorld w (T.guard p)

theorem Flow.mark {q} (a : T.Flow w u f q)
    (l : ∀ n, T.fixed r n < q) (m : T.Mark w c p) : T.Mark u (f c) p := by
  have needed : T.guard p < q :=
    l _
  have e := a.ends _ needed _ m.toSite m.edge m.key
  have h : T.guard p = relabel f (T.guard p) := fixed_map a.toEmbed _ _ m.key
  rw [← h] at e
  refine ⟨a.sites _ m.toSite m.edge.lt,e,?_⟩
  rw [h]
  exact World.support_map m.key (fun _ l => a.points _ (by rwa [World.below_iff]))

theorem routeMark (a : T.Route w u f) (m : T.Mark w c p) : T.Mark u (f c) p :=
  a.mark (T.beyond _ _ (by omega)) m

variable [WellFoundedLT X]

theorem mark_new (pay : T.data.pay (n+1) w) (p : F K r m) :
    ∃ u f x, T.Spawn w u f (T.ordBudget (n+1)) (T.ordBudget n) x ∧ T.Mark u x p := by
  obtain ⟨u,f,x,a,key,_⟩ := spawn_static pay (T.fixed_lt (r+2) (Nat.lt_succ_self n))
    (4*p.shape.depth+2)
  have l : T.guard p < T.ordBudget n :=
    T.beyond _ _ (by omega) _
  have s := World.ordinal a.new
  exact ⟨u,f,x,a,s,a.edge.less l (T.fixed_fit _ _ s.high),fixed_in _ (by omega) (World.lower key)⟩

omit [WellFoundedLT X] in
theorem WorldCopy_form (a : World.Embed T.W w w.b u f)
    (ok : Ready w w.b v) :
    label .outer (Store.map f v) p = (label .outer v p).map f :=
  a.label (M:=.outer) trivial ok _

theorem Holds.physical (h : T.Holds w d (label .outer v p)) :
    ∃ z, T.Physical w z (label .outer v p) := by
  obtain ⟨x,_,a,_⟩ := h
  exact ⟨_,a⟩

theorem Holds.ordinary (h : T.Holds w false (label .outer v p))
    (a : T.Holds w true (label .outer v p)) : T.Win w := by
  obtain ⟨_,s⟩ := h.physical
  exact h.send a (ordinary_lt s)

theorem forward (e : World.Embed T.W w w.b u id)
    (a : T.Holds w d (label .outer v p)) (early : T.Edge (T.guard p) w.b u.b) :
    T.Holds u d (label .outer v p) := by
  have h := a.map e
  rw [Tag.ident] at h
  apply h
  intro z s rel key
  rw [relabel_id,id_eq]
  exact rel.later (early.less (T.public_lt w d v p) (fit_later rel.fit rel.lt.le))

theorem copy_public (m : T.Mark w c p) (ok : Ready w w.b v)
    (a : T.Holds w d (label .outer v p)) :
    ∃ u f, World.Rebase T.W w u id ∧ u.b = w.b ∧ T.Route w u id ∧
      World.Embed T.W w w.b u f ∧ (∀ z ∈ w.points, z < c → f z = z) ∧
      (∀ z ∈ w.points, f z < c) ∧ T.Holds u d (label .outer (Store.map f v) p) := by
  obtain ⟨z,f,h⟩ := World.copy T.W m.toSite m.edge
  obtain ⟨u,e,b,g⟩ := World.overlay h m.toSite
  have route : T.Route w u id := by
    refine ⟨e.toEmbed,?_⟩
    intro q _ y _ edge _
    rwa [relabel_id,id_eq,b]
  have l : T.Edge (T.guard p) z.b u.b := by rw [h.endpoint,b]; exact m.edge
  have val := (copy_flow (T.guard p) h).form ok a (T.public_lt w d v p)
  exact ⟨u,f,e,b,route,h.toEmbed.follow g,h.fixed,
    fun _ z' => (z.below _ (h.point z')).trans_eq h.endpoint,forward g val l⟩

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! The two copies used for comprehension. The first copy of the
continuation is frozen during the second cut. The second ticket, at
a site beyond its corresponding moved register, is consumed only in
that ticket's own future prefix. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function OmegaY.Keys
variable {K r m D n i j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f g : X → X}
  {p : F K r m} {d : Bool} {v : Store K r m X}

def registered (c : X) (p : F K r m) (i : ℕ) (v : Store K r m X) :=
  Real.registered c p i v.num v.real v.ord

omit [LinearOrder X] in
theorem reg_move (c : X) (p : F K r m) (i : ℕ) (v : Store K r m X) (f : X → X) :
    (registered c p i v).rename f = registered (f c) p i (Store.map f v) := rfl

theorem reg_live (s : w.Site c) (ok : Ready w c v) (p : F K r m) (i) :
    (registered c p i v).live w w.b :=
  ⟨s,w.below _ s.mem,fun j => ok .set j,fun j => ok .ord j⟩

theorem Ready.widen (a : Ready w c v) (h : c ≤ x) : Ready w x v := by
  intro s i
  have z := a s i
  cases s with
  | num => trivial
  | ord => exact ⟨z.1,z.2.trans_le h⟩
  | set =>
    change (v.real i).live w c at z
    change (v.real i).live w x
    cases eq : v.real i with
    | outside => trivial
    | registered =>
      rw [eq] at z
      exact ⟨z.1,z.2.1.trans_le h,z.2.2⟩

theorem Ready.fixed (a : Ready w c v) (l : ∀ y ∈ w.points, y < c → f y = y) :
    Store.map f v = v := by
  have names : Real.rename f ∘ v.real = v.real := funext fun j =>
    Real.fixed (a .set j) (fun _ h => l _ h.mem)
  have ords : f ∘ v.ord = v.ord := funext fun j =>
    l _ (World.ordinal (a .ord j).1).mem (a .ord j).2
  simp only [Store.map,ren,Ren.act,names,ords]

namespace Setup
variable [WellFoundedLT X]

theorem pack (e : T.data.pay 1 w) (m : T.Mark w c p) (a : Ready w c v)
    (k : T.Holds w false (.member n (registered c p i v)))
    (h : T.Holds w true (label .outer (put v .num i n) p)) : T.Win w := by
  have high : r+1 ≤ r+2 := by omega
  have ok := (a.write (s:=.num) (z:=n) trivial i).widen m.edge.lt.le
  have live := reg_live m.toSite a p i
  apply create e high true (.member n (registered c p i v))
  · intro u f x s
    exact Real.live_map s.toEmbed live le_rfl (fun z hz _ => s.after _ hz.mem)
  · intro u f b _
    have t := (b.push (T.fixed_high _ _ high)).has ok (p:=p) (d:=true) h
    exact ⟨(b.mark (T.beyond _ _ high) m).edge,t⟩
  · intro u f b _ val
    exact (b.all k (T.fixed_high _ _ high)).send val (T.fixed_lt _ (show tick true < tick false by decide))

/-- A continuation sent below the register price survives a second cut
at that same register, where it is transferred to the copied register. -/
theorem bridge {z y : T.State}
    (b : World.Embed T.W z z.b w id) (eq : z.b = c)
    (a : World.Copy T.W w u f c (ofLex (T.guard p)).1 (ofLex (T.guard p)).2)
    (s' : w.Site c) (ok : Ready z z.b v)
    (o : w.Site x) (prior : c < x) (l : World.Future T.W u (f x) y id)
    (charge : T.Edge (T.guard p) (f c) y.b)
    (k : T.Holds z false (label .outer v p)) :
    T.Holds y false (label .outer v p) := by
  have included (i) (h : i ∈ z.points) : i ∈ w.points :=
    b.points _ (by rwa [World.below_iff])
  have fix (i) (h : i ∈ z.points) := a.fixed i (included _ h) ((z.below i h).trans_eq eq)
  have old (i) (h : i ∈ z.points) : f i < f x :=
    a.less (included i h) o.mem (w.below _ o.mem) (((z.below i h).trans_eq eq).trans prior)
  have base := (b.follow a.toEmbed).chain l.toEmbed old
  have same : (label .outer v p).map (id ∘ f ∘ id) = label .outer v p := by
    have e := WorldCopy_form (p:=p) base ok
    rw [ok.fixed (f:=id ∘ f ∘ id) (fun _ m _ => fix _ m)] at e
    exact e.symm
  have t := k.map base
  rw [same] at t
  apply t
  intro d s edge key
  have key' : Allocation.Supported (ofLex (T.charge z false (label .outer v p))).2
      (w.low w.b) := by
    rw [World.below_iff]
    exact Allocation.Supported.mono key (fun _ => included _)
  have rk := a.inner _ _ d c (by rw [World.below_iff]; exact included _ s.mem)
    (by rw [World.below_iff]; exact s'.mem) key' (by rw [← eq]; exact edge)
  have pr : relabel f (T.charge z false (label .outer v p)) =
      T.charge z false (label .outer v p) := by
    unfold relabel
    rw [stay key fix]
    rfl
  have first : T.Edge (relabel f (T.charge z false (label .outer v p))) (f d) (f c) := rk
  change T.Edge (relabel f _) (f d) _
  rw [pr] at first ⊢
  exact first.later (charge.less (T.public_lt z _ _ _) (fit_later first.fit first.lt.le))

theorem unpack (m : T.Mark w c p) (a : Ready w c v)
    (h : T.Holds w true (.member n (registered c p i v)))
    (k : T.Holds w false (label .outer (put v .num i n) p)) : T.Win w := by
  have prior := a.write (s:=.num) (z:=n) trivial i
  obtain ⟨z,f,first⟩ := World.copy T.W m.toSite m.edge
  have k' := (copy_flow (T.guard p) first).form (prior.widen m.edge.lt.le) k
    (T.public_lt w false _ _)
  have fix₁ := prior.fixed first.fixed
  rw [fix₁] at k'
  have ok := first.body.toEmbed.ready prior
  rw [fix₁] at ok
  obtain ⟨u,left,b,embed⟩ := World.overlay first m.toSite
  have mark : T.Edge (T.guard p) c u.b := by rw [b]; exact m.edge
  have site : u.Site c := left.site m.toSite
  obtain ⟨s,g,second⟩ := World.copy T.W site mark
  obtain ⟨x,sx,live,_,_,y,d,hg⟩ := h
  cases d with
  | atom =>
    have less : c < x := live.2.1
    have here : u.Site x := left.site sx
    obtain ⟨t,l,e,_⟩ := World.restrict T.W (second.site here)
    have step := hg.transport sx (w.below _ sx.mem) left.toEmbed
    rw [Tag.ident] at step
    have evidence := good_iff.mp (step.transport here (u.below _ here.mem) second.toEmbed) t id l
    rw [Tag.ident] at evidence
    change T.Edge (T.guard p) (g c) t.b ∧
      T.Holds t true (label .outer (Store.map g (put v .num i n)) p) at evidence
    have fixed := prior.fixed (f:=g) (fun z p d => second.fixed z (left.point p) d)
    rw [fixed] at evidence
    have old := bridge embed first.endpoint second site ok here less l evidence.1 k'
    apply left.raise
    apply second.toRebase.raise
    rw [e]
    exact (show Answer T.P t.b t.tickets from old.ordinary evidence.2).raise
      (l.bound.trans (s.below _ (second.site here).mem).le)

#print axioms unpack
end Setup
end OmegaY.PTO.Gap.Comp.Compact

/-! At an endpoint with no available answer, installing a well-behaved
continuation reveals a nonwinning instance of its argument. These
eliminators combine the elementary allocation and invoke steps while
preserving the particular movement of physical names. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u z : T.State} {c x : X} {f g : X → X}
  {p q : F K r m} {s : Kind} {d : Bool} {v : Store K r m X}

theorem routeTrans (a : T.Route w u f) (b : T.Route u z g) : T.Route w z (g ∘ f) := by
  refine ⟨a.toEmbed.follow b.toEmbed,?_⟩
  intro q lt y h e key
  have old (l) (m : l ∈ w.points) : f l ∈ u.points :=
    a.points _ (by rwa [World.below_iff])
  have l : relabel f q < T.ordBudget 0 := by
    apply Prices.earlier.mpr
    have eq := Prices.earlier.mp lt
    obtain ⟨v,he⟩ := Allocation.Supported.template key
    change Earlier _ (move f (ofLex q).2) _ _
    rw [← he,move_eval]
    rw [← he] at eq
    exact earlier_move (f:=fun i => (w.points.orderIsoOfFin rfl i).val)
      (fun i => a.le _ (by rw [World.below_iff]; exact (w.points.orderIsoOfFin rfl i).2)) v eq
  rw [← relabel_comp]
  exact b.ends _ l _ (a.sites _ h e.lt) (a.ends q lt _ h e key)
    (World.support_map key old)

theorem routePrior (a : T.Route w u f) (s : w.Site c) (l : Ready w c v) :
    Ready u (f c) (Store.map f v) := by
  intro i j
  have m := a.live (w.below _ s.mem).le
    (fun y hy => a.toEmbed.less hy.mem s.mem (w.below _ s.mem)) (l i j)
  cases i <;> exact m

theorem routeName (a : T.Route w u f) {y : Arg (Real K r m X) X s}
    (l : Live w w.b s y) : Live u u.b s (next f s y) :=
  a.live le_rfl (fun _ h lt => u.below _ (a.sites _ h lt).mem) l

variable [WellFoundedLT X]
structure Loss (T : Setup K r m D X) (n : ℕ) (w : T.State) : Prop where
  pay : T.data.pay n w
  loss : ¬ T.Win w

namespace Loss

theorem lower (a : T.Loss n w) (l : j ≤ n) : T.Loss j w :=
  ⟨T.rules.lower l a.pay,a.loss⟩

theorem build (a : T.Loss (n+1) w) (ok : Ready w w.b v) (d) (p : F K r m)
    (call : Callable d p)
    (code : ∀ u f, T.Route w u f → T.Loss n u →
      T.data.demand u d (Store.map f v) p → T.Win u) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u d (Store.map f v) p := by
  by_contra h
  apply a.loss
  apply T.lawOps.alloc d p call a.pay ok
  · intro u f b e demand
    exact Classical.byContradiction fun l => l (code u f b ⟨e,l⟩ demand)
  · intro u f b e val
    exact Classical.byContradiction fun l => h ⟨u,f,b,⟨e,l⟩,val⟩

theorem opened (a : T.Loss (n+1) w) (ok : Ready w w.b v) (call : Callable true p)
    (k : T.data.has w false v p) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.demand u true (Store.map f v) p := by
  by_contra h
  obtain ⟨u,f,b,l,v⟩ := a.build ok true p call
    (fun _ _ b l d => (h ⟨_,_,b,l,d⟩).elim)
  exact l.loss (T.rules.invoke (b.ready ok) (routeVal b ok k) v)

theorem arrow (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w true v (p.imp q)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u true (Store.map f v) q) := by
  by_contra no
  obtain ⟨u,f,b,l,y⟩ := a.build ok false p trivial (by
    intro u f b l arg
    have r : T.data.has u true (Store.map f v) p := arg
    obtain ⟨t,g,d,z,k⟩ := l.build (b.ready ok) false q trivial (by
      intro t g d z e
      change T.data.has t true (Store.map g (Store.map f v)) q at e
      rw [Store.compose] at e
      exact (no ⟨_,_,routeTrans b d,z,.inr e⟩).elim)
    exact z.loss (T.rules.invoke (d.ready (b.ready ok))
      (routeVal d (b.ready ok) (routeVal b ok h)) ⟨routeVal d (b.ready ok) r,k⟩) |>.elim)
  exact no ⟨u,f,b,l.lower (Nat.le_succ _),.inl y⟩

theorem inst (a : T.Loss (n+1) w) (ok : Ready w w.b v) (h : T.data.has w true v (.all s i p))
    {y : Arg (Real K r m X) X s} (l : Live w w.b s y) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i y)) p := by
  by_contra no
  obtain ⟨u,f,b,q,k⟩ := a.build (ok.write l i) false p trivial (by
    intro u f b q val
    exact (no ⟨_,_,b,q,val⟩).elim)
  rw [Store.write] at k
  exact q.loss (T.rules.invoke (b.ready ok) (routeVal b ok h) ⟨_,routeName b l,k⟩)

theorem neg (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w true v p.neg) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u false (Store.map f v) p := by
  obtain ⟨u,f,b,l,e|e⟩ := a.arrow ok h
  · exact ⟨u,f,b,l,e⟩
  exact (l.loss (Holds.finish e)).elim

theorem both (a : T.Loss (n+5) w) (ok : Ready w w.b v) (h : T.data.has w false v (p.both q)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      (T.data.has u false (Store.map f v) p ∨ T.data.has u false (Store.map f v) q) := by
  obtain ⟨u,f,b,l,e⟩ := a.opened (p:=p.both q) ok trivial h
  obtain ⟨t,g,d,y,k|k⟩ := l.arrow (b.ready ok) e.1
  · rw [Store.compose] at k
    exact ⟨_,_,routeTrans b d,y.lower (by omega),.inl k⟩
  obtain ⟨s,j,m,o,q⟩ := y.neg (d.ready (b.ready ok)) k
  rw [Store.compose,Store.compose] at q
  exact ⟨_,_,routeTrans (routeTrans b d) m,o,.inr q⟩

theorem witness (a : T.Loss (n+2) w) (ok : Ready w w.b v) (h : T.data.has w false v (F.ex s i p))
    {x : Arg (Real K r m X) X s} (m : Live w w.b s x) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ T.data.has u true (Store.map f (put v s i x)) p.neg := by
  obtain ⟨u,f,b,l,e⟩ := a.opened (p:=F.ex s i p) ok trivial h
  obtain ⟨t,g,d,y,k⟩ := l.inst (b.ready ok) e.1 (routeName b m)
  rw [← Store.write,Store.compose] at k
  exact ⟨_,_,routeTrans b d,y,k⟩

end Loss
end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Real comprehension, both implications. Each instance gets a new
registration, and its parameter environment is strictly earlier. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function
variable {K r m D n i j : ℕ} {X : Type} {v : Store K r m X} {p : F K r m}

theorem unchanged {s : Kind} (free : ¬ p.free s i) (a : Arg (Real K r m X) X s) :
    Agree p (put v s i a) v := by
  intro t y hy
  have e : ¬(s = t ∧ y = i) := by
    rintro ⟨rfl,rfl⟩
    exact free hy
  cases s <;> cases t <;> simp only [get,put,true_and] at * <;>
    first | rfl | rw [update_of_ne e]

abbrev joined (c : X) (p : F K r m) (i j : ℕ) (v : Store K r m X) :=
  put v .set j (registered c p i v)

abbrev row (c : X) (p : F K r m) (i j n : ℕ) (v : Store K r m X) :=
  put (joined c p i j v) .num i n

theorem row_map (c) (i j n) (f : X → X) :
    Store.map f (row c p i j n v) = row (f c) p i j n (Store.map f v) := by
  rw [row,joined,Store.write,Store.write]
  rfl

theorem row_eq (c) (i j n) (free : ¬p.free .set j) :
    Agree p (row c p i j n v) (put v .num i n) :=
  unchanged (v:=put v .num i n) free (registered c p i v)

namespace Setup
variable [LinearOrder X] [WellFoundedLT X]
  {T : Setup K r m D X} {w u : T.State} {c : X}

omit [WellFoundedLT X] in
theorem row_ready (m : T.Mark w c p) (a : Ready w c v) (i j n) :
    Ready w w.b (row c p i j n v) :=
  ((a.widen m.edge.lt.le).write (s:=.set) (z:=registered c p i v) (reg_live m.toSite a p i) j).write
    (s:=.num) (z:=n) trivial i

omit [WellFoundedLT X] in
theorem row_mem :
    label .outer (row c p i j n v) (.atom (.mem i j)) =
      Tag.member n (registered c p i v) := by
  simp [label,evalAtom,row,joined,put]

theorem comp_row (m : T.Mark w c p) (a : Ready w c v) (free : ¬p.free .set j)
    (h : T.Loss 7 w)
    (k : T.data.has w false (row c p i j n v) ((F.atom (.mem i j)).iff p)) : False := by
  have b := row_ready m a i j n
  obtain ⟨u,f,route,l,left|right⟩ := h.both b k
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp (.atom (.mem i j)) p) (route.ready b) trivial left
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply unpack key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.1
    exact Holds.cast y.2 ((row_eq _ i j n free).label _)
  · obtain ⟨_,g,flow,o,y⟩ := l.opened (p:=.imp p (.atom (.mem i j))) (route.ready b) trivial right
    have e := routeTrans route flow
    have key := routeMark e m
    have ok := routePrior e m.toSite a
    rw [Store.compose,row_map] at y
    apply o.loss
    apply pack o.pay key ok (i:=i) (n:=n)
    · rw [← row_mem (j:=j)]
      exact y.2
    exact Holds.cast y.1 ((row_eq _ i j n free).label _)

theorem comprehension (T : Setup K r m D X) (i j : ℕ) (p : F K r m) (free : ¬p.free .set j) :
    T.data.supplies (F.compre i j p) := by
  refine ⟨13,?_⟩
  intro w v pay ok k
  obtain ⟨u,f,c,s,m⟩ := mark_new pay p
  apply s.raise
  by_contra no
  have loss : T.Loss 12 u := ⟨s.pay,no⟩
  have a := s.prior ok
  have b := s.toEmbed.ready ok
  have real : Live u u.b .set (registered c p i (Store.map f v)) := reg_live m.toSite a p i
  have l := (s.push (T.fixed_high _ _ (by omega))).has ok k
  obtain ⟨z,g,r,o,t⟩ := loss.witness (s:=.set) (i:=j)
    (p:=.all .num i ((F.atom (.mem i j)).iff p)) b l real
  have v' := b.write (s:=.set) real j
  obtain ⟨_,h,d,y,k'⟩ := o.neg (r.ready v') t
  obtain ⟨_,l,e,ls,n,_,n'⟩ := y.opened (p:=.all .num i ((F.atom (.mem i j)).iff p))
    (d.ready (r.ready v')) trivial k'
  have path := routeTrans (routeTrans r d) e
  refine comp_row (routeMark path m) (routePrior path m.toSite a) free ls (i:=i) (n:=n) ?_
  rw [← row_map]
  simp only [row,Store.write,Store.compose,next,id_eq,Real.comp] at n' ⊢
  exact n'

#print axioms comprehension
end Setup
end OmegaY.PTO.Gap.Comp.Compact

/-! Boundedness uses one common marker, allocated before the numerical
challenge. The continuation of the bounded existential stays in place
while the unbounded witness and positive evidence are copied below it. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n i j k : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {c x : X} {f : X → X}
  {p : F K r m} {v : Store K r m X} {s : Kind}

theorem name (a : x ∈ w.ord) : Live w w.b .ord (K:=K) (r:=r) (m:=m) x :=
  ⟨a,w.below _ (World.ordinal a).mem⟩

theorem existsPrior (o : c ∈ w.ord) (a : T.Route w u f) : f c ∈ u.ord :=
  a.ord _ o (w.below _ (World.ordinal o).mem)

omit [LinearOrder X] in
theorem ignore_y (free : ¬p.free .ord j) (v : Store K r m X) (i : ℕ) (x c : X) :
    Agree p (put (put v .ord j c) .ord i x) (put v .ord i x) :=
  Agree.write (i:=i) (s:=.ord) (unchanged (p:=.all .ord i p) (fun h => free h.2) c) x

variable [WellFoundedLT X]

theorem Loss.give (a : T.Loss (n+4) w) (ok : Ready w w.b v)
    (h : T.data.has w false v (F.ex s i p)) {y : Arg (Real K r m X) X s}
    (b : Live w w.b s y) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧
      T.data.has u false (Store.map f (put v s i y)) p := by
  obtain ⟨u,f,r,l,t⟩ := a.witness ok h b
  obtain ⟨z,g,d,o,k⟩ := l.neg (r.ready (ok.write b i)) t
  rw [Store.compose] at k
  exact ⟨z,_,routeTrans r d,o,k⟩

theorem Loss.take (a : T.Loss (n+4) w) (ok : Ready w w.b v)
    (h : T.data.has w true v (F.ex s i p)) :
    ∃ u f, T.Route w u f ∧ T.Loss n u ∧ ∃ y, Live u u.b s y ∧
      T.data.has u true (put (Store.map f v) s i y) p := by
  obtain ⟨u,f,r,l,t⟩ := a.neg (p:=.all s i p.neg) ok h
  obtain ⟨z,g,d,o,y,b,k⟩ := l.opened (p:=.all s i p.neg) (r.ready ok) trivial t
  rw [Store.compose] at k
  have rd := routeTrans r d
  obtain ⟨_,h,e,q,m⟩ := o.opened (p:=p.neg) ((rd.ready ok).write b i) trivial k
  rw [Store.write,Store.compose] at m
  exact ⟨_,_,routeTrans rd e,q,_,routeName e b,m.1⟩

abbrev boundedEx (i j : ℕ) (p : F K r m) : F K r m :=
  F.ex .ord i ((F.atom (.below i j)).both p)

theorem smallWitness (l : T.Loss 9 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (ok : Ready w w.b v) (o : c ∈ w.ord) (a : x ∈ w.ord) (lt : x < c)
    (k : T.data.has w false (put v .ord j c) (boundedEx i j p))
    (h : T.data.has w true (put v .ord i x) p) : False := by
  have b := ok.write (s:=.ord) (z:=c) (name o) j
  have b' := b.write (s:=.ord) (z:=x) (name a) i
  obtain ⟨u,f,r,y,t⟩ := l.give (s:=.ord) (y:=x) b k (name a)
  obtain ⟨z,g,e,q,d|d⟩ := y.both (r.ready b') t
  · have low : (put (put v .ord j c) .ord i x).ord i < (put (put v .ord j c) .ord i x).ord j := by
      simpa [put,ne.symm]
    rw [Store.compose] at d
    have fwd := (routeOrder (routeTrans r e) b' i j).1.mpr low
    apply q.loss
    apply unit (startFinite q.pay 1)
    exact (Tag.bit_eq _ fwd) ▸ (show T.Holds z false (.bit _) from d)
  · have val : T.data.has w true (put (put v .ord j c) .ord i x) p :=
      Holds.cast h ((ignore_y free v i x c).symm.label _)
    exact q.loss (Holds.ordinary d (routeVal e (r.ready b') (routeVal r b' val)))

theorem cutWitness (l : T.Loss 9 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord) (a : x ∈ w.ord)
    (k : T.data.has w false (put v .ord j c) (boundedEx i j p))
    (h : T.data.has w true (put v .ord i x) p) : False := by
  have b := ok.widen m.edge.lt.le
  obtain ⟨u,f,e,eq,r,g,fixed,lt,val⟩ := copy_public m
    (b.write (s:=.ord) (z:=x) (name a) i) h
  have y : T.Loss 9 u := by
    obtain ⟨z,a,d⟩ := l.pay
    exact ⟨⟨z,e.site a,by rw [eq]; exact d⟩,fun h => l.loss (e.raise h)⟩
  have t := r.ready b
  have t' := routeVal r (b.write (s:=.ord) (z:=c) (name o) j) k
  rw [Store.ident] at t t'
  rw [Store.write,ok.fixed fixed] at val
  exact smallWitness y ne free t (existsPrior o r) (g.ord _ a (w.below _ (World.ordinal a).mem))
    (lt _ (World.ordinal a).mem) t' val

theorem boundInstance (l : T.Loss 15 w) (ne : i ≠ j) (free : ¬p.free .ord j)
    (m : T.Mark w c p) (ok : Ready w c v) (o : c ∈ w.ord)
    (h : T.data.has w true v (.all .num k (.ex .ord i p)))
    (t : T.data.has w false (put v .ord j c) (.all .num k (boundedEx i j p))) : False := by
  have b := ok.widen m.edge.lt.le
  obtain ⟨u,f,r,y,n,_,q⟩ := l.opened (p:=.all .num k (boundedEx i j p)) (b.write (s:=.ord) (z:=c) (name o) j) trivial t
  obtain ⟨z,g,e,d,a⟩ := y.inst (y:=n) (r.ready b) (routeVal r b h) trivial
  obtain ⟨_,s,t,l,x,live,val⟩ := d.take (e.ready ((r.ready b).write (s:=.num) (z:=n) trivial k)) a
  have path := routeTrans (routeTrans r e) t
  rw [Store.write] at q
  have q' := routeVal t (e.ready (((r.ready b).write (s:=.ord) (z:=f c)
    (name (existsPrior o r)) j).write (s:=.num) (z:=n) trivial k)) (routeVal e
      (((r.ready b).write (s:=.ord) (z:=f c) (name (existsPrior o r)) j).write
        (s:=.num) (z:=n) trivial k) q)
  have prior := (routePrior path m.toSite ok).write (s:=.num) (z:=n) trivial k
  rw [Store.compose,Store.write,Store.compose] at val
  simp only [Store.write,Store.compose,next,id_eq] at q'
  exact cutWitness l ne free (routeMark path m) prior (existsPrior o path) live.1 q' val

theorem bounded (T : Setup K r m D X) (k i j) (p : F K r m) (ne : i ≠ j) (free : ¬p.free .ord j) :
    T.data.supplies (F.bound k i j p) := by
  refine ⟨21,?_⟩
  intro w v pay ok h
  by_contra no
  have l : T.Loss 21 w := ⟨pay,no⟩
  obtain ⟨u,f,b,y,a⟩ := l.opened (p:=F.bound k i j p) ok trivial h
  obtain ⟨z,g,c,s0,m⟩ := mark_new y.pay p
  apply y.loss
  apply s0.raise
  by_contra nod
  have d : T.Loss 19 z := ⟨s0.pay,nod⟩
  have prior := s0.prior (b.ready ok)
  have uok := s0.toEmbed.ready (b.ready ok)
  have e := s0.push (T.fixed_high _ _ (by omega))
  obtain ⟨t,s,q,x,val⟩ := d.give (s:=.ord) (i:=j) (y:=c)
    (p:=.all .num k (boundedEx i j p)) uok (e.has (b.ready ok) a.2) (name s0.new)
  rw [Store.write] at val
  exact boundInstance x ne free (routeMark q m) (routePrior q m.toSite prior)
    (existsPrior s0.new q) (routeVal q uok (e.has (b.ready ok) a.1)) val

#print axioms bounded
end OmegaY.PTO.Gap.Comp.Compact.Setup
