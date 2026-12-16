import Bridge.Product

/-! The two-block cut uses exactly the tagged sum already in the
original language.  We preserve the certificate graph itself. -/

namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

theorem is_one (num : Check.NatAt V 1 r) : Index.One V r := by
  obtain ⟨z,p,e⟩ := num
  exact ⟨z,p,fun x => (e x).trans (by simp [show ¬Mem V x z from p x])⟩

theorem before_one (H : HeadData V) (num : Check.NatAt V 1 r) :
    Mem V i r ↔ Index.Zero V i := by
  refine ⟨?_,fun h => zero_in_one H h (is_one num)⟩
  intro l
  obtain ⟨z,p,e⟩ := num
  obtain rfl := ((e _).mp l).resolve_left (p _)
  exact p

theorem point_sum (H : HeadData V) (num : Check.NatAt V 1 r) (m : Mem V q H.height) :
    Address V H.height r q i j ↔ Index.Point V false H.height q i j := by
  constructor
  · rintro ⟨s,h|⟨rfl,h⟩⟩
    · exact .inl ⟨(before_one H num).mp h,s⟩
    exact .inr ⟨is_one num,h⟩
  rintro (⟨h,s⟩|⟨h,s⟩)
  · exact ⟨s,.inl ((before_one H num).mpr h)⟩
  exact ⟨H.height_ord.1 _ m _ s,.inr ⟨one_eq H h (is_one num),s⟩⟩

/-- A graph g certifying the position (1,q) is precisely a graph
of the usual lexicographic sum.  The witness g is unchanged. -/
theorem same_chart (H : HeadData V) (num : Check.NatAt V 1 r) (m : Mem V q H.height) :
    ChartAt V H.height r q t g ↔
    Head.Ord V t ∧ Index.Clean V false H.height q t g ∧
    Index.Total V false H.height q g ∧ Index.Onto V t g ∧ Index.Compare V g := by
  simp only [ChartAt,Index.Clean,Index.Total,point_sum H num m]

theorem pos_sum (H : HeadData V) (num : Check.NatAt V 1 r) (m : Mem V q H.height) :
    Pos H r q t ↔ Index.Plus V H.height q t := by
  constructor
  · intro s
    obtain ⟨g,h⟩ := asPrefix.mp s.cert
    obtain ⟨o,e⟩ := (same_chart H num m).mp h
    exact ⟨H.height_ord,PairLex.member_ord H.height_ord m,o,g,e⟩
  rintro ⟨_,_,o,g,e⟩
  exact ⟨num_old H num,m,asPrefix.mpr ⟨g,(same_chart H num m).mpr ⟨o,e⟩⟩⟩

theorem old_position (H : HeadData V) (h : Index.Zero V i) (m : Mem V q H.height) :
    Pos H i q q := by
  obtain ⟨g,_,w⟩ := zero_present H h m
  exact ⟨num_old H (n:=0) h,m,asPrefix.mpr ⟨g,w⟩⟩

theorem range_two (H : HeadData V) (num : Check.NatAt V 1 r) (s : Check.Succ V r u) :
    InRange H u t ↔ Mem V t H.height ∨ ∃ q, Mem V q H.height ∧ Index.Plus V H.height q t := by
  constructor
  · rintro ⟨i,j,m,h⟩
    rcases (s i).mp m with a|rfl
    · have e := h.unique (old_position H ((before_one H num).mp a) h.right)
      exact .inl (e.symm ▸ h.right)
    exact .inr ⟨j,h.right,(pos_sum H num h.right).mp h⟩
  rintro (a|⟨q,m,x⟩)
  · obtain ⟨z,_,w⟩ := PacketTower.zero H
    exact ⟨z,t,(s z).mpr (.inl ((before_one H num).mpr w)),old_position H w a⟩
  exact ⟨r,q,(s r).mpr (.inr rfl),(pos_sum H num m).mpr x⟩

/-- The class of ordinals has height a+a.  In particular the formula
does not require an object denoting the sum a+a itself. -/
def Height (H : HeadData V) : Prop :=
  (∀ q, Mem V q H.height → ∃ t, Index.Plus V H.height q t) ∧
  ∀ t, Head.Ord V t → Mem V t H.height ∨
    ∃ q, Mem V q H.height ∧ Index.Plus V H.height q t

def Layers (H : HeadData V) : Prop :=
  Constructible Truth.checks V ∧ LocalHist V ∧ Height H

theorem total_sum (M : Ground V) (num : Check.NatAt V 1 r) (h : Each M.toHeadData r)
    (m : Mem V q M.height) : ∃ t, Index.Plus V M.height q t := by
  obtain ⟨p,w⟩ := h q m
  obtain ⟨t,d,_⟩ := unroll M (n:=0) num w m
  exact ⟨t,(pos_sum M.toHeadData num m).mp d⟩

theorem from_layers (M : Ground V) (num : Check.NatAt V 1 r)
    (l : LocalHist V) (h : Height M.toHeadData) : Each M.toHeadData r := by
  apply (each_iff M (n:=0) num).mpr
  intro x b
  obtain ⟨q,k,m⟩ := height_open M.toHeadData _ b
  obtain ⟨t,s⟩ := h.1 q m
  have p := (pos_sum M.toHeadData num m).mpr s
  obtain ⟨g,d,run⟩ := l t p.rank
  obtain ⟨D,_⟩ := makeBook M.toHeadData run (head_at M run (pos_cut p (m:=0) num))
  exact ⟨r,q,t,num,k,p,D,trivial⟩

theorem two_blocks (M : Ground V) (num : Check.NatAt V 1 r) :
    Each M.toHeadData r ∧ Exhaust M.toHeadData r ↔ Layers M.toHeadData := by
  let H := M.toHeadData
  obtain ⟨u,_,s⟩ := H.least.1.2 r (PacketTower.numeral H num)
  constructor
  · rintro ⟨e,a⟩
    obtain ⟨v,l,c⟩ := (exhausted_iff M s (n:=0) num e).mp a
    exact ⟨v,l,fun _ m => total_sum M num e m,
      fun t o => (range_two H num s).mp ((c t).mp o)⟩
  rintro ⟨v,l,h⟩
  have e := from_layers M num l h
  refine ⟨e,(exhausted_iff M s (n:=0) num e).mpr ⟨v,l,fun t => ?_⟩⟩
  refine ⟨fun o => (range_two H num s).mpr (h.2 t o),?_⟩
  rintro ⟨_,_,_,p⟩
  exact p.rank

theorem segment_layers [Nonempty U] :
    (∀ p ∈ segment 0, Valid V (fun _ => True) p) ↔
    ∃ M : Ground V, Layers M.toHeadData := by
  constructor
  · intro h
    obtain ⟨M,s⟩ := (loose_models 0).mp (fun _ e => h _ (.inr e))
    obtain ⟨r,n,_⟩ := Check.in_omega M.toHeadData 1
    exact ⟨M,(two_blocks M n).mp ⟨(one_instance M (n:=0) n).2.1.mp s,
      (Syntax.cover_valid M.toHeadData (n:=0) n).mp (h _ (.inl rfl))⟩⟩
  rintro ⟨M,h⟩
  obtain ⟨r,n,_⟩ := Check.in_omega M.toHeadData 1
  obtain ⟨e,c⟩ := (two_blocks M n).mpr h
  rintro p (rfl|w)
  · exact (Syntax.cover_valid M.toHeadData (n:=0) n).mpr c
  exact (loose_models 0).mpr ⟨M,(one_instance M (n:=0) n).2.1.mpr e⟩ p w

#print axioms same_chart
#print axioms pos_sum
#print axioms range_two
#print axioms two_blocks
#print axioms segment_layers
end GapStudy.RealGap
