import GapNext.Placement

/-! A set-sized internal schedule of four marks for every row of
the desired ordinal recursion. All parameters precede the marks and
the last rank is available even when the internal domain is empty. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


theorem Clock.compatible (A : Clock H a q c) (B : Clock H a i b)
    (m : Levels.Through V q i) : A.index i = b := by
  let Q := fun j => Levels.Through V i j ∧ A.index j=B.index j
  have d : Def V {id} Q := by
    have test := (through_small (V:=V) (.const i) (PacketTower.ident (U:=U))).and
      ((exists_mem (.const c) ((A.small (ident.fst id) (Term.snd _ _)).and
        (B.small (ident.fst id) (Term.snd _ _)))).or
        ((A.small PacketTower.ident (.const c)).and (B.small PacketTower.ident (.const c))))
    apply test.congr
    intro j
    refine and_congr_right fun l => ?_
    constructor
    · rintro (⟨v,_,a,b⟩|⟨a,b⟩) <;> exact a.trans b.symm
    intro e
    rcases A.through (Levels.Through.trans A.span m l) with h|h
    · exact .inl ⟨_,h,rfl,e.symm⟩
    exact .inr ⟨h,e.symm.trans h⟩
  have all : ∀ j, Levels.Through V i j → Q j := by
    apply PacketTower.induction H B.span d
    intro j l ih
    refine ⟨l,Check.ext H _ _ (fun x => ?_)⟩
    rw [A.chart (Levels.Through.trans A.span m l),B.chart l]
    exact or_congr Iff.rfl (exists_congr fun k => and_congr_right fun t => by rw [(ih _ t).2])
  exact (all i (.inr rfl)).2.trans B.end_eq

theorem support_time (M : Ground V) (l : Layers M.toHeadData) (s : Finset U) :
    ∃ t b g z, Mem V t M.height ∧ Index.Plus V M.height t b ∧ Runs V b g z ∧
      ∀ y ∈ s, Mem V y z := by
  let H := M.toHeadData
  obtain ⟨x,f⟩ := packet_set H s
  obtain ⟨r,n,_⟩ := Check.in_omega H 1
  obtain ⟨t,b,g,z,u,k,e⟩ := ((two_blocks M n).mpr l).2 x
  obtain ⟨L,F⟩ := family H k
  obtain ⟨_,_,p⟩ := k.2.2.2.2
  have tr := F.trans H _ (.inr rfl)
  exact ⟨t,b,g,z,u.right,(pos_sum H n u.right).mp u,k,f z ((F.unique p).symm ▸ tr) e⟩

theorem extend_support (M : Ground V) (l : Layers M.toHeadData)
    (a : Mem V q M.height) (m : Levels.Through V q i)
    (e : Index.Plus V M.height i b) (k : Runs V b f z) :
    ∃ P, ∃ S : Tower M.toHeadData P q, S.root=M.carrier ∧ S.L i=z := by
  let H := M.toHeadData
  obtain ⟨c,r⟩ := l.2.2.1 _ a
  obtain ⟨g,d,h⟩ := l.2.1 _ r.2.2.1
  obtain ⟨P,s,p⟩ := store_above M l g
  obtain ⟨A⟩ := clock H r
  obtain ⟨B⟩ := clock H e
  have base : Levels.Through V c M.height := by
    by_cases t : Mem V M.height c
    · exact .inl t
    exact .inr (HeadClock.initial_eq H h.1 H.height_ord.1 (sum_left H r) t).symm
  obtain ⟨_,_,w⟩ := head_at M h base
  obtain ⟨S,u,_,read⟩ := make_tower_at H s p a A h w
  have y := read i m
  rw [A.compatible B m] at y
  obtain ⟨_,_,t⟩ := k.2.2.2.2
  have n := h.2.2.2.1 _ _ _ _ y
  exact ⟨P,S,u,((n.2.1 _ _ _ ((coherent H k h (.inr rfl) n.1 _ _ _).mp t)).1).symm⟩

structure Marks (H : HeadData V) (cap start top : U) where
  a : U → U
  b : U → U
  c : U → U
  d : U → U
  dom : Head.Ord V cap
  times : ∀ {i}, Levels.Through V top i → Levels.Through V (a i) start ∧ Mem V (a i) (b i) ∧
    Mem V (b i) (c i) ∧ Mem V (c i) (d i) ∧ Mem V (d i) cap
  prior : ∀ {i j}, Mem V i j → Levels.Through V top j → Mem V (d i) (a j)
  last : ∀ {X : Type} {Γ : Set (X → U)} {i x : X → U}, Term Γ i → Term Γ x →
    Def V Γ (fun z => Levels.Through V top (i z) ∧ d (i z) = x z)

theorem marks (H : HeadData V) (s : Mem V i H.height) (b : Mem V t H.height) :
    ∃ c, Mem V c H.height ∧ Mem V i c ∧ Nonempty (Marks H c i t) := by
  classical
  obtain ⟨e,o,k⟩ := old_succ H b
  obtain ⟨z,z0,_⟩ := Check.in_omega H 0
  obtain ⟨u,u1,_⟩ := Check.in_omega H 1
  obtain ⟨v,v2,_⟩ := Check.in_omega H 2
  obtain ⟨w,w3,_⟩ := Check.in_omega H 3
  obtain ⟨y,y4,_⟩ := Check.in_omega H 4
  obtain ⟨m,mm,p⟩ := old_product H (num_old H y4) o
  obtain ⟨D⟩ := PacketTower.chart p
  obtain ⟨c,mc,f⟩ := old_sum H s mm
  obtain ⟨A⟩ := clock H f
  have yz := HeadClock.num_mem H z0 y4 (by decide)
  have yu := HeadClock.num_mem H u1 y4 (by decide)
  have yv := HeadClock.num_mem H v2 y4 (by decide)
  have yw := HeadClock.num_mem H w3 y4 (by decide)
  have good (j l) (h : Levels.Through V t j ∧ Mem V l y) :=
    D.total j l ⟨(k j).mpr h.1,h.2⟩
  let pos := fun j l => if h : Levels.Through V t j ∧ Mem V l y then (good j l h).choose else m
  let tick := fun l j => A.index (pos j l)
  have row (j l) (h : Levels.Through V t j) (u : Mem V l y) :
      Index.Row V D.graph j l (pos j l) := by
    rw [show pos j l = (good j l ⟨h,u⟩).choose from dif_pos ⟨h,u⟩]
    exact (good _ _ ⟨h,u⟩).choose_spec
  have inside (j l) (h : Levels.Through V t j) (u : Mem V l y) :=
    (D.clean.typed (row j l h u)).2
  have up (j l a r) (h : Levels.Through V t j) (p : Mem V l y) (s : Levels.Through V t a)
      (v : Mem V r y) (b : Index.Before V j l a r) : Mem V (tick l j) (tick r a) :=
    A.monotone (.inl (inside a r s v)) ((D.cmp _ _ _ (row _ _ h p) _ _ _ (row _ _ s v)).2.mpr b)
  have non := inside t z (.inr rfl) yz
  refine ⟨c,mc,sum_pos H f non,⟨⟨tick z,tick u,tick v,tick w,A.ord,?_,?_,?_⟩⟩⟩
  · intro j h
    have low : PacketTower.Below V i (tick z j) :=
      fun _ v => (A.chart (.inl (inside j z h yz)) _).mpr (.inl v)
    have lo : Levels.Through V (tick z j) i := by
      by_cases k : Mem V i (tick z j)
      · exact .inl k
      exact .inr (HeadClock.initial_eq H ((A.through (.inl (inside j z h yz))).ord A.ord)
        f.1.1 low k).symm
    exact ⟨lo,up _ _ _ _ h yz h yu (.inr ⟨rfl,HeadClock.num_mem H z0 u1 (by decide)⟩),
      up _ _ _ _ h yu h yv (.inr ⟨rfl,HeadClock.num_mem H u1 v2 (by decide)⟩),
      up _ _ _ _ h yv h yw (.inr ⟨rfl,HeadClock.num_mem H v2 w3 (by decide)⟩),
      A.end_eq ▸ A.monotone (.inr rfl) (inside j w h yw)⟩
  · intro j l h k
    exact up _ _ _ _ (.inl (k.down (PairLex.member_ord H.height_ord b) h)) yw k yz (.inl h)
  intro X Γ j x a h
  apply ((through_small (.const t) a).and (exists_mem (.const m)
    ((PacketTower.row H D.graph (a.fst id) (.const w) (Term.snd _ _)).and
      (A.small (Term.snd _ _) (h.fst id))))).congr
  intro α
  refine and_congr_right fun l => ?_
  constructor
  · rintro ⟨r,_,b,p⟩
    obtain rfl := HeadClock.chart_injective D (row (j α) w l yw) b
    exact p
  exact fun p => ⟨_,inside _ _ l yw,row _ _ l yw,p⟩

#print axioms Clock.compatible
#print axioms extend_support
#print axioms marks
end GapStudy.GapNext

