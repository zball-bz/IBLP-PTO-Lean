import RealGap.Addition

/-! The old head names the actual level at a.  Its countability
certificates are also certificates in the ambient universe. The
independent no-new-reals condition is stated in three equivalent ways. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Levels.History

def OmegaOne (H : HeadData V) :=
  Head.Ord V H.height ∧ Mem V H.omega H.height ∧
  (¬∃ f, Graph.Surj V f H.omega H.height) ∧
  ∀ q, Mem V q H.height → (∃ x, Mem V x q) → ∃ f, Graph.Surj V f H.omega q

theorem head_surj_outer (H : HeadData V) {f w a : Old V}
    (e : Graph.Surj (part V) f w a) : Graph.Surj V f.val w.val a.val := by
  refine ⟨(Image.onDomain_part H f w).mp e.1,?_⟩
  intro y
  constructor
  · intro m
    let Y : Old V := ⟨y,H.closed a.property m⟩
    obtain ⟨x,h⟩ := (e.2 Y).mp m
    exact ⟨x.val,(Image.entry_part H f x Y).mp h⟩
  rintro ⟨x,h⟩
  obtain ⟨i,j⟩ := Image.old_coords H f h
  exact e.range ((Image.entry_part H f ⟨x,i⟩ ⟨y,j⟩).mpr h)

theorem first_uncountable (M : Ground V) : OmegaOne M.toHeadData := by
  refine ⟨M.height_ord,omega_below M.toHeadData,M.no,?_⟩
  rintro q b ⟨x,m⟩
  have h := ((M.ordinals _).mp b).1
  let a : Old V := ⟨q,h⟩
  let w : Old V := ⟨M.omega,M.shared⟩
  obtain ⟨f,e⟩ := M.hc w ((M.nameOmega _).mpr rfl) a ⟨⟨x,M.closed h m⟩,m⟩
  exact ⟨f.val,head_surj_outer M.toHeadData e⟩

theorem exact_head (M : Ground V) (p : Runs V M.height g d) : d = M.carrier := by
  obtain ⟨v,t,h⟩ := head_at M p (.inr rfl)
  obtain ⟨u,w,k⟩ := p.2.2.2.2
  exact (p.2.2.2.1 _ _ _ _ h).2.1 _ _ _ k |>.1

theorem no_endpoint (H : HeadData V) (l : Height H) : ¬∃ t, Index.Plus V H.height H.height t := by
  rintro ⟨t,k⟩
  rcases l.2 t k.2.2.1 with u|⟨q,m,w⟩
  · exact irreflexive H _ ((sum_left H k) _ u)
  exact irreflexive H _ (PacketTower.plus_lt H w k m)

theorem structural [Nonempty U] (m : ∀ p ∈ segment 0, Valid V (fun _ => True) p) :
    Window.Products V ∧ ∃ M : Ground V, Layers M.toHeadData ∧ OmegaOne M.toHeadData ∧
      (∃ g, Runs V M.height g M.carrier) ∧ ¬∃ t, Index.Plus V M.height M.height t := by
  obtain ⟨M,l⟩ := segment_layers.mp m
  obtain ⟨g,d,h⟩ := l.2.1 _ M.height_ord
  obtain rfl := exact_head M h
  exact ⟨Window.segment_products m,M,l,first_uncountable M,⟨g,h⟩,no_endpoint _ l.2.2⟩

def OldReals (H : HeadData V) := ∀ x, RealObj V x → Mem V x H.carrier

theorem real_is_subset (H : HeadData V) : RealObj V x ↔ PacketTower.Below V x H.omega :=
  ⟨fun p i m => (H.numbers i).mp (p i m),fun p i m => (H.numbers i).mpr (p i m)⟩

theorem old_real_set (H : HeadData V) :
    ∃ d, ∀ x, Mem V x d ↔ Mem V x H.carrier ∧ RealObj V x := by
  obtain ⟨d,h⟩ := Window.cut_set H (PacketTower.sub (PacketTower.ident) (.const H.omega)) H.carrier
  exact ⟨d,fun x => (h x).trans (and_congr Iff.rfl (real_is_subset H).symm)⟩

theorem old_real_iff (H : HeadData V) (e : ∀ x, Mem V x d ↔ Mem V x H.carrier ∧ RealObj V x) :
    OldReals H ↔ (∀ x, Mem V x d ↔ RealObj V x) := by
  constructor
  · intro l x
    exact (e x).trans ⟨And.right,fun m => ⟨l x m,m⟩⟩
  exact fun l x h => ((e x).mp ((l x).mpr h)).1

/-- Agreement of the represented sets of numbers, using the natural
identification of the two number sorts. -/
def SameReals (H : HeadData V) :=
  ∀ P : Num V → Prop, Reals V P ↔ Reals (part V) (fun x => P (H.sameNumbers x))

theorem same_reals (H : HeadData V) : OldReals H ↔ SameReals H := by
  constructor
  · intro old P
    constructor
    · rintro ⟨a,h,rfl⟩
      exact ⟨⟨a,(H.old _).mpr (old _ h)⟩,fun x m => h _ m,rfl⟩
    rintro ⟨a,h,t⟩
    refine ⟨a.val,fun x m => h ⟨x,H.closed a.property m⟩ m,?_⟩
    exact funext fun i => congrFun t (H.sameNumbers.symm i)
  intro same x h
  obtain ⟨a,f,u⟩ := (same (read V x)).mp ⟨x,h,rfl⟩
  have eq : a.val=x := by
    apply Check.ext H
    intro i
    by_cases k : NatObj V i
    · exact Iff.of_eq (congrFun u (H.sameNumbers.symm ⟨i,k⟩))
    exact iff_of_false (fun m => k (f ⟨i,H.closed a.property m⟩ m)) (fun m => k (h i m))
  exact eq ▸ (H.old a.val).mp a.property

/-- It suffices to recover reals on the individual a+q carriers.
No single object collecting the histories is required. -/
def OnTail (H : HeadData V) :=
  ∀ q, Mem V q H.height → ∀ t, Index.Plus V H.height q t →
    ∀ g d, Runs V t g d → ∀ x, Mem V x d → RealObj V x → Mem V x H.carrier

theorem on_tail (M : Ground V) (h : Layers M.toHeadData) :
    OldReals M.toHeadData ↔ OnTail M.toHeadData := by
  refine ⟨fun l _ _ _ _ _ _ _ _ _ p => l _ p,?_⟩
  intro p x r
  obtain ⟨i,num,_⟩ := Check.in_omega M.toHeadData 1
  obtain ⟨q,c,g,d,v,l,k⟩ := ((two_blocks M num).mpr h).2 x
  exact p q v.right c ((pos_sum M.toHeadData num v.right).mp v) g d l x k r

#print axioms first_uncountable
#print axioms exact_head
#print axioms structural
#print axioms old_real_set
#print axioms same_reals
#print axioms on_tail
end GapStudy.RealGap
