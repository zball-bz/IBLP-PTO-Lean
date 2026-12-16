import GapBridge.FiniteCore

/-!
Adapted from Phyrion1343/WO-PTO-Lean, revision
e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
Source modules: CompTable, CompReflect, CompNames, CompType.
Changes: weaker starting edge, reindexed prices, and a bound
for each fixed signature. See the finite-multiples note.
-/
/-! A finite live diagram. A prefix embedding preserves every internal
edge whose key occurs in the diagram. In particular an embedding into
a cut preserves a stored body even if it receives arguments from the
other side of that cut. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : OpenBands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}

def move (f : X → X) (q : Key k X) : Key k X :=
  toLex (fun j => WithTop.map f (q j))

omit [LinearOrder X] in
theorem move_comp (f g : X → X) (q : Key k X) :
    move g (move f q) = move (g ∘ f) q := by
  funext i
  change WithTop.map g (WithTop.map f (q i)) = WithTop.map _ _
  cases q i <;> rfl

omit [LinearOrder X] in
theorem move_eval (f : X → X) (v : Template k n) (a : Fin n → X) :
    move f (eval v a) = eval v (f ∘ a) := by
  funext i
  simp only [move,OmegaY.Keys.eval,Pi.toLex_apply]
  cases v i <;> rfl

omit [LinearOrder X] in
theorem stay {f : X → X} (a : Allocation.Supported q s)
    (fix : ∀ z ∈ s, f z = z) : move f q = q := by
  funext i
  change WithTop.map f (q i) = q i
  cases h : q i with
  | top => rfl
  | coe z => simp [fix z (a _ _ h)]

theorem supported_reflect (W : OpenBands k r X) (cx : c ∈ s)
    (below : ∀ x ∈ s, x < b) (e : W.R i q c b) :
    ∃ f : X → X, StrictMonoOn f (↑s : Set X) ∧
      (∀ x ∈ s, f x < c) ∧ (∀ x ∈ s, x < c → f x = x) ∧
      (∀ j t x y, x ∈ s → y ∈ s → Allocation.Supported t s →
        W.R j t x y → W.R j (move f t) (f x) (f y)) ∧
      ∀ j t x, x ∈ s → Allocation.Supported t s → Earlier j t i q →
        W.R j t x b → W.R j (move f t) (f x) c := by
  obtain ⟨f,m,l,z,h,g⟩ := Core.on_set W s cx below e
    (fun a => (s.orderIsoOfFin rfl a).val) (fun a => (s.orderIsoOfFin rfl a).2)
  refine ⟨f,m,l,z,?_,?_⟩
  · intro j t x y a d u
    obtain ⟨v,rfl⟩ := u.template
    rw [move_eval]
    exact h _ _ x a y d
  · intro j t x a u
    obtain ⟨v,rfl⟩ := u.template
    rw [move_eval]
    exact g _ _ x a

/-- Only ordinates need to be blocks. Every location can be frozen by
its first point. The support also includes finitely many static anchors. -/
structure World (L : ℕ) (X : Type) [LinearOrder X] (sep : X) where
  b : X
  points : Finset X
  ord : Finset X
  slot : X → Fin (L+1) → X
  tickets : Set ℕ
  middle : sep ∈ points
  below : ∀ x ∈ points, x < b
  first : ∀ a ∈ ord, slot a 0 = a
  inside : ∀ a ∈ ord, StrictMono (slot a)
  active : ∀ a ∈ ord, ∀ j, slot a j ∈ points
  high : ∀ a ∈ ord, sep < a
  across : ∀ a ∈ ord, ∀ z ∈ ord, a < z → ∀ j, slot a j < z

namespace World
variable {w u v : World L X sep} {f g : X → X} {a y z : X}

def low (w : World L X sep) (c : X) := w.points.filter (· < c)

@[simp] theorem mem_low : x ∈ w.low c ↔ x ∈ w.points ∧ x < c :=
  Finset.mem_filter

theorem lower : w.low c ⊆ w.points := Finset.filter_subset _ _
theorem below_iff : w.low w.b = w.points := Finset.filter_true_of_mem w.below

structure Cut (w : World L X sep) (c : X) : Prop where
  high : sep < c
  whole : ∀ a ∈ w.ord, a < c → ∀ j, w.slot a j < c

structure Site (w : World L X sep) (c : X)  : Prop extends Cut w c where
  mem : c ∈ w.points

theorem boundary (w : World L X sep) : w.Cut w.b :=
  ⟨w.below _ w.middle,fun a ha _ j => w.below _ (w.active a ha j)⟩

theorem ordinal (h : a ∈ w.ord) : w.Site a :=
  ⟨⟨w.high a h,fun z h' l j => w.across z h' a h l j⟩,w.first a h ▸ w.active a h 0⟩

structure Embed (W : OpenBands k r X) (w : World L X sep) (c : X)
    (u : World L X sep) (f : X → X) : Prop where
  cut : w.Cut c
  tickets : w.tickets ⊆ u.tickets
  points : ∀ x ∈ w.low c, f x ∈ u.points
  mono : StrictMonoOn f (↑(w.low c) : Set X)
  le : ∀ x ∈ w.low c, f x ≤ x
  anchors : ∀ x ∈ w.low c, x ≤ sep → f x = x
  sites : ∀ x, w.Site x → x < c → u.Site (f x)
  ord : ∀ a ∈ w.ord, a < c → f a ∈ u.ord
  slots : ∀ a ∈ w.ord, a < c → u.slot (f a) = f ∘ w.slot a
  inner : ∀ j t x y, x ∈ w.low c → y ∈ w.low c → Allocation.Supported t (w.low c) →
    W.R j t x y → W.R j (move f t) (f x) (f y)

structure Future (W : OpenBands k r X) (w : World L X sep) (c : X)
    (u : World L X sep) (f : X → X)  : Prop extends Embed W w c u f where
  bound : u.b ≤ c
  edge : ∀ j t x, x ∈ w.low c → Allocation.Supported t (w.low c) →
    W.R j t x c → W.R j (move f t) (f x) u.b

theorem Embed.into (e : Embed W w c u f) (z : y ∈ w.low c) (x : X)
    (h : x ∈ w.low y) : f x ∈ u.low (f y) := by
  obtain ⟨hx,l⟩ := mem_low.mp h
  have old : x ∈ w.low c := mem_low.mpr ⟨hx,l.trans (mem_low.mp z).2⟩
  exact mem_low.mpr ⟨e.points x old,e.mono old z l⟩

omit [LinearOrder X] in
theorem support_map {s' : Finset X} (a : Allocation.Supported q s)
    (h : ∀ x ∈ s, f x ∈ s') : Allocation.Supported (move f q) s' := by
  intro j y eq
  change WithTop.map f (q j) = ↑y at eq
  cases m : q j with
  | top => simp [m] at eq
  | coe x =>
    rw [m] at eq
    exact WithTop.coe_injective eq ▸ h x (a _ _ m)

theorem low_subset (le : y ≤ c) : w.low y ⊆ w.low c := by
  intro x h
  obtain ⟨p,l⟩ := mem_low.mp h
  exact mem_low.mpr ⟨p,l.trans_le le⟩

/-- A later instantiation of a moved closure can be used as an
instantiation of its original body. No transfer of a control edge
to the *outer* endpoint is needed. -/
theorem Embed.later (e : Embed W w c u f) (atx : w.Site x) (xc : x < c)
    (h : Future W u (f x) v g) : Future W w x v (g ∘ f) := by
  have hz : x ∈ w.low c := mem_low.mpr ⟨atx.mem,xc⟩
  have l : w.low x ⊆ w.low c := low_subset xc.le
  have into := e.into hz
  have lt (a) (m : a ∈ w.points) (p : a < x) : f a < f x :=
    (mem_low.mp (into _ (mem_low.mpr ⟨m,p⟩))).2
  refine ⟨⟨atx.toCut,e.tickets.trans h.tickets,fun y b => h.points _ (into y b),
    fun a ha z hz l' => h.mono (into _ ha) (into _ hz) (e.mono (l ha) (l hz) l'),
    fun a ha => (h.le _ (into a ha)).trans (e.le _ (l ha)),?_,?_,?_,?_,?_⟩,
    h.bound.trans (e.le _ hz),?_⟩
  · intro a ha p
    exact (h.anchors _ (into _ ha) ((e.le _ (l ha)).trans p)).trans (e.anchors _ (l ha) p)
  · intro a ha p
    exact h.sites _ (e.sites _ ha (p.trans xc)) (lt _ ha.mem p)
  · intro a ha p
    exact h.ord _ (e.ord _ ha (p.trans xc)) (lt _ (ordinal ha).mem p)
  · intro a ha p
    rw [comp_apply,h.slots _ (e.ord _ ha (p.trans xc)) (lt _ (ordinal ha).mem p),
      e.slots _ ha (p.trans xc)]
    rfl
  · intro j t a y m n sup ed
    rw [← move_comp]
    exact h.inner _ _ _ _ (into _ m) (into _ n) (support_map sup into)
      (e.inner _ _ _ _ (l m) (l n) (sup.mono l) ed)
  · intro j t a m sup ed
    rw [← move_comp]
    exact h.edge _ _ _ (into _ m) (support_map sup into)
      (e.inner _ _ _ _ (l m) hz (sup.mono l) ed)

end World
end OmegaY.PTO.Gap.Comp.Compact

/-! Exact reindexing of worlds. A call preserves the entire proper prefix
of the closure site. Activating an additional anchor leaves all live input
and output edges in place. -/
namespace OmegaY.PTO.Gap.Comp.Compact.World
open OmegaY.Keys Function
variable {k r L n : ℕ} {X : Type} [LinearOrder X] {sep : X}
  {W : OpenBands k r X} {x c b : X} {s : Finset X} {q : Key k X} {i : ℕ}
  {w u v : World L X sep} {f g : X → X} {a y z : X}

structure Rebase (W : OpenBands k r X) (w u : World L X sep) (f : X → X) :
    Prop extends Embed W w w.b u f where
  eq : w.tickets = u.tickets
  bound : u.b ≤ w.b

theorem Rebase.point (m : Rebase W w u f) {x : X} (hx : x ∈ w.points) :
    f x ∈ u.points := m.points _ (by rwa [below_iff])

theorem Rebase.site (m : Rebase W w u f) (hx : w.Site x) :
    u.Site (f x) := m.sites x hx (w.below _ hx.mem)

theorem Rebase.relay (m : Rebase W w u f) (safe : w.Site c)
    (h : Future W u (f c) v g) : Future W w c v (g ∘ f) :=
  m.toEmbed.later safe (w.below _ safe.mem) h

theorem Rebase.raise {P : ℕ → ℕ → Prop} (m : Rebase W w u f) (h : Answer P u.b u.tickets) :
    Answer P w.b w.tickets := m.eq.symm ▸ h.raise m.bound

structure Copy (W : OpenBands k r X) (w u : World L X sep) (f : X → X)
    (c : X) (i : ℕ) (q : Key k X) : Prop extends Rebase W w u f where
  endpoint : u.b = c
  body : Future W w c u f
  fixed : ∀ z ∈ w.points, z < c → f z = z
  returns : ∀ j t x, x ∈ w.points → Allocation.Supported t w.points →
    Earlier j t i q → W.R j t x w.b → W.R j (move f t) (f x) u.b

theorem copy (W : OpenBands k r X) (site : w.Site c) (pay : W.R i q c w.b) :
    ∃ u f, Copy W w u f c i q := by
  classical
  obtain ⟨f,mono,lt,fix,inner,last⟩ := supported_reflect W site.mem w.below pay
  have frozen := fix sep w.middle site.high
  have le (z) (hz : z ∈ w.points) : f z ≤ z := by
    rcases lt_or_ge z c with l|l
    · exact (fix z hz l).le
    · exact (lt z hz).le.trans l
  have old (a) (ha : a ∈ w.ord) : a ∈ w.points := (ordinal ha).mem
  have after (x) (hx : w.Site x) : sep < f x :=
    frozen.symm.trans_lt (mono w.middle hx.mem hx.high)
  letI : Nonempty X := ⟨sep⟩
  let slot := fun x => f ∘ w.slot (invFunOn f (w.points : Set X) x)
  have same (x) (h : x ∈ w.points) : slot (f x) = f ∘ w.slot x := by
    dsimp only [slot]
    rw [mono.injOn.leftInvOn_invFunOn h]
  let u : World L X sep := {
    b := c
    points := w.points.image f
    ord := w.ord.image f
    slot := slot
    tickets := w.tickets
    middle := Finset.mem_image.mpr ⟨_,w.middle,frozen⟩
    below := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact lt _ ha
    first := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha),comp_apply,w.first _ ha]
    inside := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha)]
      exact fun j l p => mono (w.active a ha j) (w.active a ha l) (w.inside _ ha p)
    active := by
      intro z h j
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [same _ (old _ ha)]
      exact Finset.mem_image_of_mem _ (w.active a ha j)
    high := by
      intro z h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      exact after _ (ordinal ha)
    across := by
      intro z h x l m j
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp l
      rw [same _ (old _ ha)]
      exact mono (w.active a ha j) (old _ hb)
        (w.across a ha b hb ((mono.lt_iff_lt (old _ ha) (old _ hb)).mp m) j)
  }
  have sites (x) (hx : w.Site x) : u.Site (f x) := by
    refine ⟨⟨after _ hx,?_⟩,Finset.mem_image_of_mem _ hx.mem⟩
    intro a ha p j
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    change slot (f z) j < f x
    rw [same _ (old _ hz)]
    exact mono (w.active _ hz j) hx.mem
      (hx.whole z hz ((mono.lt_iff_lt (old _ hz) hx.mem).mp p) j)
  have emb (y) (hy : w.Cut y) : Embed W w y u f :=
    ⟨hy,Set.Subset.rfl,fun _ h => Finset.mem_image_of_mem _ (lower h),
      fun _ a _ b l => mono (lower a) (lower b) l,fun _ h => le _ (lower h),
      fun _ h p => fix _ (lower h) (p.trans_lt site.high),fun x hx _ => sites x hx,
      fun _ h _ => Finset.mem_image_of_mem _ h,fun _ h _ => same _ (old _ h),
      fun _ _ _ _ ha hb s => inner _ _ _ _ (lower ha) (lower hb) (s.mono lower)⟩
  refine ⟨u,f,⟨emb w.b w.boundary,rfl,(w.below _ site.mem).le⟩,rfl,
    ⟨emb c site.toCut,le_rfl,?_⟩,fix,last⟩
  intro j t z m h e
  rw [stay h (fun y y' => fix y (lower y') (mem_low.mp y').2),
    fix z (lower m) (mem_low.mp m).2]
  exact e

omit [LinearOrder X] in
@[simp] theorem move_id (q : Key k X) : move id q = q := by
  funext i
  change WithTop.map id (q i) = q i
  cases q i <;> rfl

theorem anchors (W : OpenBands k r X) (w : World L X sep)
    (s : Finset X) (low : ∀ z ∈ s, z ≤ sep) :
    ∃ u, Rebase W w u id ∧ u.b = w.b ∧ s ⊆ u.points ∧ u.slot = w.slot := by
  let u : World L X sep :=
    { w with
      points := w.points ∪ s
      middle := Finset.mem_union_left _ w.middle
      below := fun x h => (Finset.mem_union.mp h).elim (w.below x)
        (fun p => (low _ p).trans_lt w.boundary.high)
      active := fun a ha j => Finset.mem_union_left _ (w.active a ha j) }
  refine ⟨u,⟨⟨w.boundary,Set.Subset.rfl,fun _ h => Finset.mem_union_left _ (lower h),
    fun _ _ _ _ h => h,fun _ _ => le_rfl,fun _ _ _ => rfl,?_,fun _ h _ => h,
    fun _ _ _ => rfl,?_⟩,rfl,le_rfl⟩,rfl,Finset.subset_union_right,rfl⟩
  · exact fun _ h _ => ⟨⟨h.high,h.whole⟩,Finset.mem_union_left _ h.mem⟩
  · intro j t a b _ _ _ e
    rwa [move_id]

end OmegaY.PTO.Gap.Comp.Compact.World

/-! A registered name carries its defining instance, not a proof of
membership. This is the hereditarily unfolded record representation.
Applying an embedding to this representation moves every captured name. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function
variable {k r K m L : ℕ} {X : Type} {f g : X → X}

inductive Real (K r m : ℕ) (X : Type) where
  | outside
  | registered (loc : X) (predicate : F K r m) (var : ℕ)
      (num : ℕ → ℕ) (real : ℕ → Real K r m X) (ord : ℕ → X)

abbrev Store (K r m : ℕ) (X : Type) := Vals (Real K r m X) X

def Real.rename (f : X → X) : Real K r m X → Real K r m X
  | .outside => .outside
  | .registered l p i n a o => .registered (f l) p i n (fun j => (a j).rename f) (f ∘ o)

def ren (K r m : ℕ) (f : X → X) : Ren (Real K r m X) X := ⟨Real.rename f,f⟩

def Store.map (f : X → X) (v : Store K r m X) := (ren K r m f).act v

theorem Real.comp (f g : X → X) (y : Real K r m X) :
    (y.rename f).rename g = y.rename (g ∘ f) := by
  induction y with
  | outside => rfl
  | registered l p i n a o ih =>
    simp only [rename,ih]
    rfl

@[simp] theorem Real.ident (y : Real K r m X) : y.rename id = y := by
  induction y with
  | outside => rfl
  | registered l p i n a o ih => simp only [rename,ih,id_eq,id_comp]

theorem Store.compose (f g : X → X) (v : Store K r m X) :
    map g (map f v) = map (g ∘ f) v := by
  dsimp only [Store.map,Ren.act,ren]
  congr 1
  funext x
  exact Real.comp _ _ _

@[simp] theorem Store.ident (v : Store K r m X) : map id v = v := by
  dsimp only [Store.map,Ren.act,ren]
  rw [id_comp]
  congr 1
  funext x
  exact Real.ident _

def next (f : X → X) : (s : Kind) → Arg (Real K r m X) X s → Arg (Real K r m X) X s
  | .num => id
  | .set => Real.rename f
  | .ord => f

theorem Store.write (f : X → X) (v : Store K r m X) (s : Kind) (i : ℕ)
    (a : Arg (Real K r m X) X s) :
    map f (put v s i a) = put (map f v) s i (next f s a) := by
  cases s <;> simp only [map,put,next,Ren.act,ren,id_eq,comp_update] at *

variable [LinearOrder X] {sep : X} {W : OpenBands (K+1) k X}
  {w u : World L X sep} {a b c x y : X} {v : Store K r m X}

def Real.live (w : World L X sep) (b : X) : Real K r m X → Prop
  | .outside => True
  | .registered x _ _ _ reg ord =>
    w.Site x ∧ x < b ∧ (∀ i, live w x (reg i)) ∧ ∀ i, ord i ∈ w.ord ∧ ord i < x

def Live (w : World L X sep) (b : X) :
    (s : Kind) → Arg (Real K r m X) X s → Prop
  | .num, _ => True
  | .set, y => y.live w b
  | .ord, a => a ∈ w.ord ∧ (a : X) < b

def Ready (w : World L X sep) (b : X) (v : Store K r m X) :=
    ∀ s i, Live w b s (get v s i)

def Prior (w : World L X sep) (b : X) (v : Store K r m X) (p : F K r m) :=
    ∀ s i, p.free s i → Live w b s (get v s i)

theorem Ready.prior (ok : Ready w b v) (p) : Prior w b v p := fun s i _ => ok s i

theorem Ready.sub (ok : Ready w b v) (σ : Names) : Ready w b (v.subst σ) := by
  intro s i
  cases s with
  | num => trivial
  | set => exact ok .set (σ.real i)
  | ord => exact ok .ord (σ.ord i)

theorem Ready.write {s} {z : Arg (Real K r m X) X s} (ok : Ready w b v)
    (hl : Live w b s z) (i) : Ready w b (put v s i z) := by
  intro t j
  by_cases h : s = t ∧ j = i
  · obtain ⟨rfl,rfl⟩ := h
    rw [get_put]
    exact hl
  cases s <;> cases t <;> simp only [put,get,true_and] at * <;>
    first | exact ok .num j | exact ok .ord j | exact ok .set j |
      rw [update_of_ne h]; first | exact ok .num j | exact ok .ord j | exact ok .set j

theorem World.Embed.less (e : World.Embed W w c u f) {x b : X}
    (px : x ∈ w.points) (pb : b ∈ w.points) (bc : b < c) (xb : x < b) :
    f x < f b := e.mono (World.mem_low.mpr ⟨px,xb.trans bc⟩)
      (World.mem_low.mpr ⟨pb,bc⟩) xb

theorem Real.live_map {Y : Real K r m X} (e : World.Embed W w c u f)
    (h : Y.live w b) (bc : b ≤ c)
    (lo : ∀ x, w.Site x → x < b → f x < a) : (Y.rename f).live u a := by
  induction Y generalizing a b with
  | outside => trivial
  | registered x p i n reg ord ih =>
    obtain ⟨site,lt,stored,before⟩ := h
    have hi := lt.trans_le bc
    refine ⟨e.sites _ site hi,lo _ site lt,?_,?_⟩
    · exact fun j => ih j (stored j) hi.le (fun z dz => e.less dz.mem site.mem hi)
    · intro j
      obtain ⟨hz,l⟩ := before j
      exact ⟨e.ord _ hz (l.trans hi),e.less (World.ordinal hz).mem site.mem hi l⟩

theorem World.Embed.live (e : World.Embed W w c u f) (bc : b ≤ c)
    (lo : ∀ x, w.Site x → x < b → f x < a)
    {s} {z : Arg (Real K r m X) X s} (h : Live w b s z) :
    Live u a s (next f s z) := by
  cases s with
  | num => trivial
  | set => exact Real.live_map e h bc lo
  | ord => exact ⟨e.ord z h.1 (h.2.trans_le bc),lo _ (World.ordinal h.1) h.2⟩

theorem World.Embed.ready (e : World.Embed W w c u f)
    (ok : Ready w c v) : Ready u u.b (Store.map f v) := by
  intro s i
  have a := e.live le_rfl (fun x hx l => u.below _ (e.sites _ hx l).mem) (ok s i)
  cases s <;> exact a

theorem World.Embed.prior {p : F K r m} (e : World.Embed W w c u f)
    (atx : w.Site x) (xc : x < c) (h : Prior w x v p) :
    Prior u (f x) (Store.map f v) p := by
  intro s i hi
  have a := e.live xc.le (fun z hz => e.less hz.mem atx.mem xc) (h s i hi)
  cases s <;> exact a

theorem Real.fixed {Y : Real K r m X} (live : Y.live w c)
    (fix : ∀ x, w.Site x → x < c → f x = x) : Y.rename f = Y := by
  induction Y generalizing c with
  | outside => rfl
  | registered l p i n reg ord ih =>
    obtain ⟨h,lt,a,b⟩ := live
    have reals : (fun j => (reg j).rename f) = reg :=
      funext (fun j => ih j (a j) (fun z hz l' => fix z hz (l'.trans lt)))
    have ords : f ∘ ord = ord := funext fun j =>
      fix _ (World.ordinal (b j).1) ((b j).2.trans lt)
    rw [rename,fix _ h lt,reals,ords]

end OmegaY.PTO.Gap.Comp.Compact

/-! Public and private contracts are instantiated before assigning
prices. Atomic comparisons become literal unit or empty contracts.
A recursive symbol remains a constant, with its actual parameters. -/
namespace OmegaY.PTO.Gap.Comp.Compact
open Aux Function OneY.PairPTO.ACA
variable {K r m k L : ℕ} {X : Type} {f g : X → X}

abbrev Input (K r m : ℕ) (X : Type) := Args m ℕ (Real K r m X) X

def Input.map (f : X → X) (a : Input K r m X) : Input K r m X :=
  ⟨a.num,Real.rename f ∘ a.real,f ∘ a.ord⟩

inductive Mode (K r : ℕ) (X : Type) where
  | outer
  | localAt (j : Fin r) (t : Keys K X)

def Mode.map (f : X → X) : Mode K r X → Mode K r X
  | .outer => .outer
  | .localAt j t => .localAt j (f ∘ t)

inductive Tag (K r m : ℕ) (X : Type) where
  | unit
  | empty
  | member (n : ℕ) (y : Real K r m X)
  | query (i : Fin r) (t : Keys K X) (a : Input K r m X)
  | imp (M : Mode K r X) (v : Store K r m X) (p q : F K r m)
  | all (M : Mode K r X) (v : Store K r m X) (s : Kind) (i : ℕ) (p : F K r m)

namespace Tag
def map (f : X → X) : Tag K r m X → Tag K r m X
  | .unit => .unit
  | .empty => .empty
  | .member n y => .member n (y.rename f)
  | .query i t a => .query i (f ∘ t) (Input.map f a)
  | .imp M v p q => .imp (M.map f) (Store.map f v) p q
  | .all M v s i p => .all (M.map f) (Store.map f v) s i p

@[simp] theorem ident (t : Tag K r m X) : t.map id = t := by
  have a (z : Input K r m X) : Input.map id z = z := by
    have l : Real.rename id ∘ z.real = z.real := funext fun _ => Real.ident _
    simp only [Input.map,l,id_comp]
  have b (z : Mode K r X) : z.map id = z := by cases z <;> rfl
  cases t <;> simp only [map,id_comp,Real.ident,Store.ident,a,b]

theorem compose (t : Tag K r m X) (f g : X → X) :
    (t.map f).map g = t.map (g ∘ f) := by
  have a (z : Input K r m X) : Input.map g (Input.map f z) = Input.map (g ∘ f) z := by
    dsimp only [Input.map]
    congr 1
    funext j
    exact Real.comp _ _ _
  have b (z : Mode K r X) : (z.map f).map g = z.map (g ∘ f) := by
    cases z <;> rfl
  cases t <;> simp only [map,Real.comp,Store.compose,a,b]
  rfl

open scoped Classical in
noncomputable def bit (p : Prop) : Tag K r m X := if p then .unit else .empty

@[simp] theorem bit_eq (p : Prop) (h : p) : bit (K:=K) (r:=r) (m:=m) (X:=X) p = .unit :=
  if_pos h

@[simp] theorem bit_ne (p : Prop) (h : ¬p) : bit (K:=K) (r:=r) (m:=m) (X:=X) p = .empty :=
  if_neg h

theorem bit_map (p : Prop) : (bit (K:=K) (r:=r) (m:=m) (X:=X) p).map f = bit p := by
  unfold bit
  split <;> rfl
end Tag

variable [LinearOrder X] {sep : X} {W : OpenBands (K+1) k X}
  {w u : World L X sep} {b c x : X} {v : Store K r m X}

def Mode.ok (M : Mode K r X) (i : Fin r) (u : Keys K X) :=
  Monotone u ∧ match M with
    | .outer => True
    | .localAt j t => i < j ∨ i = j ∧ toLex u < toLex t

open scoped Classical in
noncomputable def evalAtom (M : Mode K r X) (v : Store K r m X) :
    Atom K r m → Tag K r m X
  | .bot => .empty
  | .numEq i j => .bit (v.num i = v.num j)
  | .test t i j => .bit (standard t (v.num i) (v.num j))
  | .mem i j => .member (v.num i) (v.real j)
  | .same i j => .bit (v.ord i = v.ord j)
  | .below i j => .bit (v.ord i < v.ord j)
  | .legal u => .bit (Monotone (v.ord ∘ u))
  | .past u t => .bit (Monotone (v.ord ∘ u) ∧ toLex (v.ord ∘ u) < toLex (v.ord ∘ t))
  | .call j u a => if M.ok j (v.ord ∘ u) then .query j (v.ord ∘ u) (v.arg a) else .empty

noncomputable def label (M : Mode K r X) (v : Store K r m X) :
    F K r m → Tag K r m X
  | .atom a => evalAtom M v a
  | .imp p q => .imp M v p q
  | .all s i p => .all M v s i p

def Present (w : World L X sep) (b : X) (t : Keys K X) :=
  ∀ i, t i ∈ w.ord ∧ t i < b

def Mode.present (w : World L X sep) (b : X) : Mode K r X → Prop
  | .outer => True
  | .localAt _ t => Present w b t ∧ Monotone t

theorem Ready.key (ok : Ready w b v) (u : Keys K ℕ) : Present w b (v.ord ∘ u) :=
  fun i => ok .ord (u i)

namespace World
variable {s t : Keys K X}

theorem Embed.cmp (e : Embed W w c u f) (a b) (m : a ∈ w.ord ∧ a < c)
    (n : b ∈ w.ord ∧ b < c) :
    (f a < f b ↔ a < b) ∧ (f a = f b ↔ a = b) ∧ (f a ≤ f b ↔ a ≤ b) := by
  have x : a ∈ w.low c := mem_low.mpr ⟨(ordinal m.1).mem,m.2⟩
  have y : b ∈ w.low c := mem_low.mpr ⟨(ordinal n.1).mem,n.2⟩
  exact ⟨e.mono.lt_iff_lt x y,⟨e.mono.injOn x y,congrArg f⟩,e.mono.le_iff_le x y⟩

theorem Embed.ordered (e : Embed W w c u f) (p : Present w c t) :
    Monotone (f ∘ t) ↔ Monotone t :=
  ⟨fun h i j a => (e.cmp _ _ (p i) (p j)).2.2.mp (h a),
   fun h i j a => (e.cmp _ _ (p i) (p j)).2.2.mpr (h a)⟩

theorem Embed.lex (e : Embed W w c u f) (p : Present w c s) (q : Present w c t) :
    toLex (f ∘ s) < toLex (f ∘ t) ↔ toLex s < toLex t := by
  constructor
  · rintro ⟨i,l,d⟩
    exact ⟨i,fun j h => (e.cmp _ _ (p j) (q j)).2.1.mp (l j h),
      (e.cmp _ _ (p i) (q i)).1.mp d⟩
  · rintro ⟨i,l,d⟩
    exact ⟨i,fun j h => congrArg f (l j h),(e.cmp _ _ (p i) (q i)).1.mpr d⟩

theorem Embed.allowed (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (i : Fin r) (p : Present w c t) :
    (M.map f).ok i (f ∘ t) ↔ M.ok i t := by
  cases M with
  | outer => exact and_congr (e.ordered p) Iff.rfl
  | localAt j s =>
    exact and_congr (e.ordered p)
      (or_congr Iff.rfl (and_congr Iff.rfl (e.lex p a.1)))

theorem Embed.atom (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (ok : Ready w c v) (p : Atom K r m) :
    evalAtom (M.map f) (Store.map f v) p = (evalAtom M v p).map f := by
  have A (i j) := e.cmp _ _ (ok .ord i) (ok .ord j)
  have h (u : Keys K ℕ) : (Store.map f v).ord ∘ u = f ∘ (v.ord ∘ u) := rfl
  cases p with
  | bot | mem => rfl
  | numEq | test => exact (Tag.bit_map _).symm
  | same i j =>
    simp only [evalAtom,Tag.bit_map]
    exact congrArg Tag.bit (propext (A i j).2.1)
  | below i j =>
    simp only [evalAtom,Tag.bit_map]
    exact congrArg Tag.bit (propext (A i j).1)
  | legal s =>
    simp only [evalAtom,Tag.bit_map,h,e.ordered (ok.key s)]
  | past s t =>
    simp only [evalAtom,Tag.bit_map,h,e.ordered (ok.key s),e.lex (ok.key s) (ok.key t)]
  | call j s l =>
    rw [evalAtom,evalAtom]
    have hl : (M.map f).ok j ((Store.map f v).ord ∘ s) ↔ M.ok j (v.ord ∘ s) :=
      e.allowed a j (ok.key s)
    by_cases hy : M.ok j (v.ord ∘ s)
    · rw [if_pos (hl.mpr hy),if_pos hy]
      rfl
    · rw [if_neg (mt hl.mp hy),if_neg hy]
      rfl

theorem Embed.label (e : Embed W w c u f) {M : Mode K r X}
    (a : Mode.present w c M) (ok : Ready w c v) (p : F K r m) :
    Compact.label (M.map f) (Store.map f v) p = (Compact.label M v p).map f := by
  cases p with
  | atom p => exact e.atom a ok p
  | imp | all => rfl

end World
end OmegaY.PTO.Gap.Comp.Compact
