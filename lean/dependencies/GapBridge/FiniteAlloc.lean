import GapBridge.FiniteMove

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompExtend, CompSpawn, CompFit, CompAlloc.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! Composition of prefix embeddings, and installation of a fresh block.
The same fresh block can service an ordinary closure site, an ordinal
name, or a comprehension register. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function OmegaY.Keys
variable {K r m D k L : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {x c : X} {f g : X → X} {W : OpenBands k r X}
namespace World
variable {w u v : World L X sep}

theorem Embed.chain (e : Embed W w w.b u f) (h : Embed W u c v g)
    (lt : ∀ z ∈ w.points, f z < c) :
    Embed W w w.b v (g ∘ f) := by
  have into (a) (b : a ∈ w.low w.b) : f a ∈ u.low c :=
    mem_low.mpr ⟨e.points _ b,lt a (lower b)⟩
  refine ⟨w.boundary,e.tickets.trans h.tickets,fun y b => h.points _ (into y b),
    fun _ ha _ hb l => h.mono (into _ ha) (into _ hb) (e.mono ha hb l),
    fun a ha => (h.le _ (into a ha)).trans (e.le _ ha),?_,?_,?_,?_,?_⟩
  · intro a ha p
    exact (h.anchors _ (into _ ha) ((e.le _ ha).trans p)).trans (e.anchors _ ha p)
  · intro a ha p
    exact h.sites _ (e.sites _ ha p) (lt _ ha.mem)
  · intro a ha p
    exact h.ord _ (e.ord _ ha p) (lt _ (ordinal ha).mem)
  · intro a ha p
    rw [comp_apply,h.slots _ (e.ord _ ha p) (lt _ (ordinal ha).mem),e.slots _ ha p]
    rfl
  · intro j t a y m n sup ed
    rw [← move_comp]
    exact h.inner _ _ _ _ (into _ m) (into _ n) (support_map sup into)
      (e.inner _ _ _ _ m n sup ed)

theorem Embed.follow (e : Embed W w w.b u f) (h : Embed W u u.b v g) :
    Embed W w w.b v (g ∘ f) :=
  e.chain h (fun _ m => u.below _ (e.points _ (by rwa [below_iff])))

structure Extended (W : OpenBands k r X) (w u : World L X sep)
    (e : X) (v : Fin (L+1) → X) : Prop extends Rebase W w u id where
  same : u.b = w.b
  later : ∀ z ∈ w.points, z < e
  reserve : u.Site e
  prior : e < v 0
  new : v 0 ∈ u.ord
  positions : u.slot (v 0) = v

theorem extend (W : OpenBands k r X) (w : World L X sep) (e : X) (v : Fin (L+1) → X)
    (after : ∀ z ∈ w.points, z < e) (prior : e < v 0) (mono : StrictMono v)
    (below : ∀ j, v j < w.b) : ∃ u, Extended W w u e v := by
  let s := insert e (w.points ∪ Finset.univ.image v)
  let t := insert (v 0) w.ord
  let block := update w.slot (v 0) v
  have incl : w.points ⊆ s :=
    Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have old (a) (h : a ∈ w.ord) : a < v 0 := (after _ (ordinal h).mem).trans prior
  have stay (a) (h : a ∈ w.ord) : block a = w.slot a := update_of_ne (old _ h).ne _ _
  have hi := after _ w.middle
  have now : block (v 0) = v := update_self _ _ _
  let u : World L X sep := {
    b := w.b
    points := s
    ord := t
    slot := block
    tickets := w.tickets
    middle := incl w.middle
    below := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact prior.trans (below _)
      rcases Finset.mem_union.mp h with l|l
      · exact w.below _ l
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp l
      exact below i
    first := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]
      rw [stay _ h,w.first _ h]
    inside := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]; exact mono
      rw [stay _ h]; exact w.inside _ h
    active := by
      intro z h j
      rcases Finset.mem_insert.mp h with rfl|h
      · rw [now]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      rw [stay _ h]
      exact incl (w.active _ h j)
    high := by
      intro z h
      rcases Finset.mem_insert.mp h with rfl|h
      · exact hi.trans prior
      exact w.high _ h
    across := by
      intro z h y a l j
      rcases Finset.mem_insert.mp h with rfl|h
      · rcases Finset.mem_insert.mp a with rfl|a
        · exact (lt_irrefl _ l).elim
        · exact (l.not_ge (old _ a).le).elim
      rw [stay _ h]
      rcases Finset.mem_insert.mp a with rfl|a
      · exact (after _ (w.active _ h j)).trans prior
      exact w.across _ h _ a l j
  }
  have prefixCut (x) (hx : w.Cut x) (le : x ≤ e) : u.Cut x := by
    refine ⟨hx.high,?_⟩
    intro y hy l j
    rcases Finset.mem_insert.mp hy with rfl|hy
    · exact ((l.trans_le le).not_ge prior.le).elim
    change block y j < x
    rw [stay _ hy]
    exact hx.whole _ hy l j
  have reserve : u.Site e :=
    ⟨prefixCut _ ⟨hi,fun _ h _ j => after _ (w.active _ h j)⟩ le_rfl,
      Finset.mem_insert_self _ _⟩
  refine ⟨u,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => incl (lower h),fun _ _ _ _ l => l,
    fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => Finset.mem_insert_of_mem h,
    fun _ h _ => stay _ h,?_⟩,rfl,le_rfl⟩,rfl,after,reserve,prior,Finset.mem_insert_self _ _,now⟩
  · exact fun _ h _ => ⟨prefixCut _ h.toCut (after _ h.mem).le,incl h.mem⟩
  · intro j t a b _ _ _ h
    rwa [move_id]

end World
namespace Setup
variable {T : Setup K r m D X} {w u v : T.State} {p q : Prices.Price K X}

omit [LinearOrder X] in
@[simp] theorem relabel_id (q : Prices.Price K X) : relabel id q = q := by
  simp [relabel]

omit [LinearOrder X] in
theorem relabel_comp (f g : X → X) (q : Prices.Price K X) :
    relabel g (relabel f q) = relabel (g ∘ f) q := by
  simp [relabel,move_comp]

theorem Flow.less (e : T.Flow w u f p) (l : q ≤ p) : T.Flow w u f q :=
  ⟨e.toEmbed,fun _ lt => e.ends _ (lt.trans_le l)⟩

theorem Flow.extend (e : T.Flow w u f p) (h : World.Embed T.W u u.b v id)
    (b : v.b = u.b) : T.Flow w v f p := by
  refine ⟨e.toEmbed.follow h,?_⟩
  intro a l z hz ed s
  rw [b]
  exact e.ends a l z hz ed s

theorem Flow.sub (e : T.Flow w u f p) (h : World.Embed T.W v v.b w id)
    (b : w.b = v.b) : T.Flow v u f p := by
  refine ⟨h.follow e.toEmbed,?_⟩
  intro a l z hz ed s
  rw [← b] at ed
  have m := h.sites z hz (v.below _ hz.mem)
  exact e.ends a l z m ed (s.mono (fun _ l => h.points _ (by rwa [World.below_iff])))

end Setup
end OmegaY.PTO.Gap.Comp.Compact

/-! Allocation with a reserve selected after the copy. Interior keys
of captured references are returned before the new closure is tested.
This permits a body to run at any later copy of the closure. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u v : T.State} {x c : X} {f g : X → X}
  {p q t : Prices.Price K X}

structure Spawn (T : Setup K r m D X) (w u : T.State) (f : X → X)
    (p q : Prices.Price K X) (x : X) : Prop extends Flow T w u f p where
  eq : w.tickets = u.tickets
  lt : u.b < w.b
  new : x ∈ u.ord
  after : ∀ a ∈ w.points, f a < x
  edge : T.Edge q x u.b
  pay : T.Pay u q
  stored : ∀ v g, World.Future T.W u x v g →
    T.Flow w v (g ∘ f) p ∧ T.Pay v (relabel g q)

/-- Build the new reserve and record from a reflected diagram.
The reserve price has already been chosen at this point. -/
theorem spawnAt (control : T.Edge p u.b w.b) (a : T.Flow w u f p)
    (eq : w.tickets = u.tickets) (l : q < p) (fit : FitsAt q u.b)
    (sup : T.inWorld u q) : ∃ v x, T.Spawn w v f p q x ∧
      (∀ z ∈ u.points, z ∈ v.points ∧ z < x) ∧ (∀ a ∈ u.ord, u.slot a = v.slot a) := by
  let L := Prices.width D
  have e : T.Edge q u.b w.b := control.less l fit
  obtain ⟨b,slots⟩ := Space.slots control (Prices.earlier.mp l) e sup u.below (L+2)
  obtain ⟨v,body⟩ := World.extend T.W u (b 0) (fun i => b i.succ)
    (fun _ h => slots.after _ h 0) (slots.mono (Fin.succ_pos _))
    (fun _ _ h => slots.mono (Fin.succ_lt_succ_iff.mpr h))
    (fun _ => (T.W.valid (slots.toCut _)).2.2)
  let x := b (Fin.succ (0 : Fin (L+1)))
  have fresh : x ∈ v.ord := body.new
  have old (a) (ha : a ∈ u.points) : a ∈ v.low x :=
    World.mem_low.mpr ⟨body.point ha,(body.later _ ha).trans body.prior⟩
  have stay (z) (h : z ∈ w.points) : f z ∈ u.points :=
    a.points _ (by rwa [World.below_iff])
  have before (z) (h : z ∈ w.points) : f z < x := (World.mem_low.mp (old _ (stay z h))).2
  refine ⟨v,x,⟨a.extend body.toEmbed body.same,eq.trans body.eq,
    body.same.trans_lt control.lt,fresh,before,?_,?_,?_⟩,
    fun _ h => World.mem_low.mp (old _ h),fun a h =>
      (body.slots _ h (u.below _ (World.ordinal h).mem)).symm⟩
  · rw [body.same]; exact slots.toCut _
  · rw [Pay,body.same]; exact ⟨_,body.reserve,slots.toCut _⟩
  intro y g h
  refine ⟨⟨(a.extend body.toEmbed body.same).toEmbed.chain h.toEmbed before,?_⟩,
    g (b 0),h.sites _ body.reserve body.prior,?_⟩
  · intro t lt z hz rel key
    rw [← relabel_comp]
    have pos := stay _ hz.mem
    have support := World.support_map key stay
    exact h.edge _ _ _ (old _ pos) (support.mono (fun _ m => old _ m))
      (slots.capture _ _ _ pos support (a.ends t lt _ hz rel key) _)
  · exact h.edge _ _ _ (World.mem_low.mpr ⟨body.reserve.mem,body.prior⟩)
      (sup.mono (fun _ m => old _ m)) (slots.between _ _ (Fin.succ_pos _))

/-- Extra anchors are activated on demand, before the control cut. -/
theorem spawn (T : Setup K r m D X) {w : T.State} (pay : T.Pay w p)
    (s : Finset X) (low : ∀ z ∈ s, z ≤ T.A.sep)
    (next : (u : T.State) → (X → X) → Prices.Price K X)
    (ok : ∀ u f, T.Flow w u f p → s ⊆ u.points →
      next u f < p ∧ FitsAt (next u f) u.b ∧ T.inWorld u (next u f)) :
    ∃ u f v x, T.Spawn w v f p (next u f) x ∧ s ⊆ v.points ∧
      (∀ z ∈ s, z < x) ∧ (∀ a ∈ u.ord, u.slot a = v.slot a) := by
  obtain ⟨b,site,e⟩ := pay
  obtain ⟨z,g,h,sub,_⟩ := World.anchors T.W w s low
  have ed : T.Edge p b z.b := h.symm ▸ e
  obtain ⟨u,f,m⟩ := World.copy T.W (g.site site) ed
  have inner (l) (hl : l ∈ s) : f l = l := m.fixed _ (sub hl) ((low _ hl).trans_lt site.high)
  have names : s ⊆ u.points := fun _ hl => inner _ hl ▸ m.point (sub hl)
  have a := (copy_flow p m).sub g.toEmbed h
  obtain ⟨l,fit,sup⟩ := ok u f a names
  have orig : T.Edge p u.b w.b := by rw [m.endpoint]; exact e
  obtain ⟨v,x,body,inc,slots⟩ := spawnAt orig a (g.eq.trans m.eq) l fit sup
  exact ⟨u,f,v,x,body,fun _ hl => (inc _ (names hl)).1,
    fun _ hl => (inc _ (names hl)).2,slots⟩

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Price support for a newly installed contract. A single anchor
suffices in addition to the physical coordinates already present. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x c : X} {f g : X → X}
  {p q : Prices.Price K X} {k : Aux.Keys K X} {M : Mode K r X}
  {v : Store K r m X} {d : Bool} {t : Tag K r m X}

theorem dyn_fits {b} (present : Present w b k) (ok : Monotone k)
    (cut : w.Cut b) (j d) : FitsAt (T.dyn w j k d) b ∧ T.inWorld w (T.dyn w j k d) := by
  let a := fun i => if i = Fin.last K then Prices.Grid.index D d else 0
  have step (l i) (li : l ≤ i) : w.slot (k l) (a l) ≤ w.slot (k i) (a i) := by
    rcases (ok li).lt_or_eq with h|h
    · have low := w.across _ (present l).1 _ (present i).1 h (a l)
      exact low.le.trans ((w.first _ (present i).1).symm.trans_le
        ((w.inside _ (present i).1).monotone (Fin.zero_le _)))
    rw [h]
    apply (w.inside _ (present i).1).monotone
    rcases li.lt_or_eq with hl|rfl
    · have ne : l ≠ Fin.last K := (hl.trans_le (Fin.le_last _)).ne
      simp [a,ne]
    exact le_rfl
  have both (i : Fin (K+1)) (z : X) (e : (ofLex (T.dyn w j k d)).2 i = ↑z) :
      z ≤ b ∧ z ∈ w.points := by
    have eq : w.slot (k i) (a i) = z := WithTop.coe_injective e
    rw [← eq]
    exact ⟨(cut.whole _ (present i).1 (present i).2 _).le,w.active _ (present i).1 _⟩
  exact ⟨⟨fun l i h => WithTop.coe_le_coe.mpr (step _ _ h),fun i z e => (both i z e).1⟩,
    fun i z e => (both i z e).2⟩

def extra (d : Bool) : Tag K r m X → ℕ
  | .imp .outer _ p q => 4*(max p.shape.depth q.shape.depth+1)+tick d
  | .all .outer _ _ _ p => 4*(p.shape.depth+1)+tick d
  | _ => tick d

omit [LinearOrder X] in
theorem extra_map (f : X → X) (d) (t : Tag K r m X) : extra d (t.map f) = extra d t := by
  cases t with
  | imp M | all M => cases M <;> rfl
  | _ => rfl

theorem with_station (j) (h : T.station j n ∈ w.points) : T.inWorld w (T.fixed j n) := by
  intro a z eq
  have e : T.station j n = z := WithTop.coe_injective eq
  exact e ▸ h

theorem fixed_in (j) (l : j≤r) (h : T.anchor n ∈ w.points) : T.inWorld w (T.fixed j n) :=
  with_station j (by rw [T.station_low l];exact h)

theorem Physical.fits (h : T.Physical w x t) (cut : w.Cut x)
    (a : T.anchor (extra d t) ∈ w.points) :
    FitsAt (T.charge w d t) x ∧ T.inWorld w (T.charge w d t) := by
  cases t with
  | imp M | all M =>
    cases M with
    | outer => exact ⟨T.fixed_fit _ _ cut.high,fixed_in _ (by omega) a⟩
    | localAt => exact dyn_fits h.1.1 h.1.2 cut _ _
  | query => exact dyn_fits h.1 h.2.1 cut _ _
  | _ => exact ⟨T.fixed_fit _ _ cut.high,fixed_in _ (by omega) a⟩

theorem physical (ok : Ready w x v) (h : M.present w x)
    (p : F K r m) : T.Physical w x (label M v p) := by
  cases p with
  | imp | all => exact ⟨h,ok.prior _⟩
  | atom a =>
    have bit (b : Prop) : T.Physical w x (.bit b) := by
      unfold Tag.bit
      split <;> trivial
    cases a with
    | bot => trivial
    | mem i j => exact ok .set j
    | call i s a =>
      rw [label,evalAtom]
      split
      next yes =>
        exact ⟨ok.key s,yes.1,fun j => ok .set (a.real j),fun j => ok .ord (a.ord j)⟩
      next => trivial
    | _ => exact bit _

theorem Spawn.prior (a : T.Spawn w u f p q x) (ok : Ready w w.b v) :
    Ready u x (Store.map f v) := by
  intro s i
  have m := a.live le_rfl (fun z hz _ => a.after z hz.mem) (ok s i)
  cases s <;> exact m

theorem Spawn.precedes (a : T.Spawn w u f p q x) (h : M.present w w.b) :
    (M.map f).present u x := by
  cases M with
  | outer => trivial
  | localAt j t =>
    exact ⟨fun i => ⟨a.ord _ (h.1 i).1 (h.1 i).2,
      a.after _ (World.ordinal (h.1 i).1).mem⟩,(a.ordered h.1).mpr h.2⟩

theorem Spawn.ready (a : T.Spawn w u f p q x) (ok : Ready w w.b v) (h : M.present w w.b)
    (b : F K r m) : T.Physical u x ((label M v b).map f) := by
  rw [← a.toEmbed.label h ok]
  exact physical (a.prior ok) (a.precedes h) _

theorem Spawn.weaken (a : T.Spawn w u f p q x) {b : Prices.Price K X}
    (l : b ≤ p) : T.Spawn w u f b q x :=
  ⟨a.toFlow.less l,a.eq,a.lt,a.new,a.after,a.edge,a.pay,fun z g e =>
    ⟨((a.stored z g e).1).less l,(a.stored z g e).2⟩⟩

theorem spawn_static (pay : T.Pay w p) {j} (l : T.fixed j n < p) (i : ℕ) :
    ∃ u f x, T.Spawn w u f p (T.fixed j n) x ∧
      T.anchor i ∈ u.low x ∧ T.station j n ∈ u.low x := by
  let s : Finset X := {T.anchor i,T.station j n}
  have low (z) (hz : z ∈ s) : z ≤ T.A.sep := by
    simp only [s,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · exact (T.A.below _).le
    exact (T.station_below _ _).le
  have one : T.anchor i ∈ s := Finset.mem_insert_self _ _
  have two : T.station j n ∈ s := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  obtain ⟨_,f,u,x,a,sub,lt,_⟩ := T.spawn pay s low (fun _ _ => T.fixed j n)
    (fun _ _ _ inc => ⟨l,T.fixed_fit _ _ (World.boundary _).high,with_station _ (inc two)⟩)
  exact ⟨u,f,x,a,World.mem_low.mpr ⟨sub one,lt _ one⟩,World.mem_low.mpr ⟨sub two,lt _ two⟩⟩

theorem Spawn.body {j} (a : T.Spawn w u f p (T.fixed j n) x)
    (b : T.station j n ∈ u.low x) {z} (e : World.Future T.W u x z g) :
    T.Flow w z (g ∘ f) p ∧ T.Pay z (T.fixed j n) := by
  obtain ⟨l,r⟩ := a.stored _ _ e
  rw [← fixed_map e.toEmbed j n (with_station _ (World.lower b))] at r
  exact ⟨l,r⟩

end OmegaY.PTO.Gap.Comp.Compact.Setup

/-! Allocation and the two independent executions supported by a new
record. Both continuations work at the smaller payment. -/
namespace OmegaY.PTO.Gap.Comp.Compact.Setup
open Aux Function OmegaY.Keys
variable {K r m D n j : ℕ} {X : Type} [LinearOrder X]
  {T : Setup K r m D X} {w u : T.State} {x : X} {f g : X → X}
  {p q : Prices.Price K X} {v : Store K r m X} {d : Bool} {t : Tag K r m X}
  [WellFoundedLT X]

omit [WellFoundedLT X] in
theorem Spawn.raise (a : T.Spawn w u f p q x) (h : T.Win u) : T.Win w :=
  by unfold Win; rw [a.eq]; exact Answer.raise h a.lt.le

theorem Spawn.install (a : T.Spawn w u f p q x) (high : T.Above q)
    (atx : T.Physical u x (t.map f)) (key : T.anchor (extra d t) ∈ u.points)
    (code : ∀ v g, World.Future T.W u x v g →
      T.Consume v (T.Holds v) d (t.map (g ∘ f))) :
    T.Holds u d (t.map f) := by
  have s := World.ordinal a.new
  have l : T.charge u d (t.map f) < q :=
    high _ _ _
  obtain ⟨fit,sup⟩ := atx.fits (d:=d) s.toCut (by rwa [extra_map])
  refine ⟨_,s,atx,sup,a.edge.less l fit,_,Same.atom _,good_iff.mpr ?_⟩
  intro v g h
  rw [Tag.compose]
  exact code _ _ h

/-- Numerical, ordinary and private closures all use the same allocator.
The premise for the body is checked before the closure can be supplied
to its continuation. -/
theorem create (pay : T.Pay w (T.fixed j (n+1))) (high : r+1 ≤ j)
    (d : Bool) (t : Tag K r m X)
    (live : ∀ u f x, T.Spawn w u f (T.fixed j (n+1)) (T.fixed j n) x →
      T.Physical u x (t.map f))
    (body : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.Consume u (T.Holds u) d (t.map f))
    (next : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.Holds u d (t.map f) → T.Win u) : T.Win w := by
  obtain ⟨u,f,x,a,key,fixed⟩ := spawn_static pay (T.fixed_lt j (Nat.lt_succ_self n)) (extra d t)
  apply a.raise
  apply next u f a.toFlow a.pay
  apply a.install (T.fixed_high _ _ high) (live _ _ _ a) (World.lower key)
  intro z g e
  obtain ⟨l,r⟩ := a.body fixed e
  exact body _ _ l r

theorem allocate (d : Bool) (p : F K r m) (callable : Callable d p)
    (pay : T.Pay w (T.fixed j (n+1))) (high : r+1 ≤ j) (ok : Ready w w.b v)
    (body : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.data.demand u d (Store.map f v) p → T.Win u)
    (next : ∀ u f, T.Flow w u f (T.fixed j (n+1)) → T.Pay u (T.fixed j n) →
      T.data.has u d (Store.map f v) p → T.Win u) : T.Win w := by
  apply create pay high d (label .outer v p) (fun _ _ _ a => a.ready (M:=.outer) ok trivial _)
  · intro u f flow pay
    rw [← flow.toEmbed.label (M:=.outer) trivial ok]
    have h := body u f flow pay
    cases d with
    | false => exact h
    | true =>
      cases p with
      | atom => exact False.elim callable
      | imp => exact fun a b => h ⟨a,b⟩
      | all => exact fun a b c => h ⟨a,b,c⟩
  · intro u f flow pay val
    rw [← flow.toEmbed.label (M:=.outer) trivial ok] at val
    exact next u f flow pay val

theorem lawOps (T : Setup K r m D X) : T.LawOps := by
  have downgrade {w u : T.State} {f} {n}
      (h : T.Flow w u f (T.fixed (r+2) (n+1))) : T.Route w u f :=
    h.less (T.fixed_lt _ (Nat.zero_lt_succ _)).le
  constructor
  · intro w v n d p h e ok body next
    exact allocate d p h e (show r+1 ≤ r+2 by omega) ok
      (fun _ _ l => body _ _ (downgrade l)) (fun _ _ l => next _ _ (downgrade l))
  · intro w n e next
    obtain ⟨u,f,x,a,_,_⟩ := spawn_static e (T.fixed_lt (r+2) (Nat.lt_succ_self n)) 0
    exact a.raise (next _ _ (downgrade a.toFlow) a.pay _ a.new
      (fun _ h => a.after _ (World.ordinal h).mem))

theorem unit (pay : T.Pay w (T.numBudget 1)) (h : T.Holds w false .unit) : T.Win w := by
  have high : r+1 ≤ r+1 := by omega
  apply create pay high true .unit (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial)
  intro u f a _ val
  exact (a.all h (T.fixed_high _ _ high)).send val (T.fixed_lt _ (show tick true < tick false by decide))

theorem issue (pay : T.Pay w (T.numBudget 1)) (ticket : n ∈ w.tickets)
    (h : T.Holds w false (.member n .outside)) : T.Win w := by
  have high : r+1 ≤ r+1 := by omega
  apply create pay high true (.member n .outside) (fun _ _ _ _ => trivial)
  · exact fun _ _ a _ => a.tickets ticket
  intro u f a _ val
  exact (a.all h (T.fixed_high _ _ high)).send val (T.fixed_lt _ (show tick true < tick false by decide))

end OmegaY.PTO.Gap.Comp.Compact.Setup
