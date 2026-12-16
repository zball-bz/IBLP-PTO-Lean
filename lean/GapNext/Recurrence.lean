import GapNext.Recovery

/-! Recursion on an internally ranked relation. Rows are subsets of
a specified target set. The update is an arbitrary boundedly definable
predicate of a set of ordered pairs, and it only depends on earlier
rows. No assertion that all histories form a set is needed. -/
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


structure Recurrence (H : HeadData V) where
  I : U
  D : U
  top : U
  bound : Mem V top H.height
  rank : U → U → Prop
  update : U → U → U → Prop
  rank_def : HeadClock.Small₂ V rank
  step_def : Small₃ V update
  total : ∀ j, Mem V j I → ∃ t, Mem V t top ∧ rank j t
  single : ∀ {j t u}, Mem V j I → Mem V t top → Mem V u top → rank j t → rank j u → t=u
  depends : ∀ {j t x f g}, Mem V j I → Mem V t top → rank j t → Mem V x D →
    (∀ u, Mem V u t → ∀ i, Mem V i I → rank i u → ∀ y, Mem V y D →
      (Graph.Entry V f i y ↔ Graph.Entry V g i y)) →
    (update j x f ↔ update j x g)

namespace Recurrence
variable (R : Recurrence H)
variable {j' a' f' : X → U}

theorem ord : Head.Ord V R.top := PairLex.member_ord H.height_ord R.bound

def Correct (k f : U) :=
  ∀ t, Mem V t R.top → Levels.Through V k t →
    ∀ j, Mem V j R.I → R.rank j t → ∀ x, Mem V x R.D →
      (Graph.Entry V f j x ↔ R.update j x f)

def Agree (t f g : U) :=
  ∀ j, Mem V j R.I → R.rank j t → ∀ x, Mem V x R.D →
    (Graph.Entry V f j x ↔ Graph.Entry V g j x)

def Earlier (k f g : U) :=
  ∀ t, Mem V t k → R.Agree t f g

theorem correct_def (k : Term Γ j') (f : Term Γ f') :
    Def V Γ (fun x => R.Correct (j' x) (f' x)) := by
  refine all_in (.const R.top) ?_
  intro X' Γ' π a t p
  refine (through_small (a.term k) p).imp (all_in (.const R.I) ?_)
  intro Y Δ ρ b j l
  refine (R.rank_def l (b.term p)).imp (all_in (.const R.D) ?_)
  intro Z Θ σ c x m
  let e := (a.trans (b.trans c)).term f
  exact (Def.entry e (c.term l) m).iff (R.step_def (c.term l) m e)

theorem agree_def (f g : U) : Def V {id} (fun t => R.Agree t f g) := by
  refine all_in (.const R.I) ?_
  intro X Γ π a j l
  refine (R.rank_def l (a.term PacketTower.ident)).imp (all_in (.const R.D) ?_)
  intro Y Δ ρ b x m
  exact (Def.entry (.const f) (b.term l) m).iff (Def.entry (.const g) (b.term l) m)

theorem agree (ko : Head.Ord V k) (lo : Head.Ord V l) (p : R.Correct k f) (s : R.Correct l g) (t0 : Mem V t R.top)
    (qt : Levels.Through V k t) (ut : Levels.Through V l t) : R.Agree t f g := by
  have o := PairLex.member_ord R.ord t0
  refine PacketTower.induction H o (R.agree_def f g) ?_ t (.inr rfl)
  intro r e ih j mj b x mx
  have r0 : Mem V r R.top := e.elim (R.ord.1 _ t0 _) (fun a => a.symm ▸ t0)
  have low : Levels.Through V k r := by
    rcases e with w|rfl
    · exact .inl (qt.down ko w)
    exact qt
  have high : Levels.Through V l r := by
    rcases e with w|rfl
    · exact .inl (ut.down lo w)
    exact ut
  exact (p r r0 low j mj b x mx).trans
    ((R.depends mj r0 b mx ih).trans (s r r0 high j mj b x mx).symm)

def Collect (k box j x : U) :=
  ∃ t, Mem V t k ∧ R.rank j t ∧ ∃ f, Mem V f box ∧ R.Correct t f ∧ Graph.Entry V f j x

def Write (k f j x : U) :=
  ∃ t, Mem V t R.top ∧ Levels.Through V k t ∧ R.rank j t ∧ R.update j x f

def Made (F : U → U → Prop) (g : U) :=
  ∀ j, Mem V j R.I → ∀ x, Mem V x R.D → (Graph.Entry V g j x ↔ F j x)

theorem collect_earlier (k0 : Levels.Through V R.top k)
    (p : ∀ t, Mem V t k → ∃ g, Mem V g b ∧ R.Correct t g)
    (m : R.Made (R.Collect k b) f)
    (t0 : Mem V t k) (u : R.Correct t g) :
    R.Agree t f g := by
  have tt := k0.down R.ord t0
  intro j mj h x mx
  rw [m _ mj _ mx]
  constructor
  · rintro ⟨r,a,y,w,_,q,l⟩
    obtain rfl := R.single mj tt (k0.down R.ord a) h y
    exact (R.agree (PairLex.member_ord R.ord tt) (PairLex.member_ord R.ord tt) q u tt (.inr rfl) (.inr rfl) j mj h x mx).mp l
  intro l
  obtain ⟨w,a,q⟩ := p t t0
  exact ⟨t,t0,h,w,a,q,(R.agree (PairLex.member_ord R.ord tt) (PairLex.member_ord R.ord tt) q u tt (.inr rfl) (.inr rfl) j mj h x mx).mpr l⟩

theorem collect_correct (k0 : Levels.Through V R.top k)
    (p : ∀ t, Mem V t k → ∃ g, Mem V g b ∧ R.Correct t g)
    (m : R.Made (R.Collect k b) f) (t0 : Mem V t k)
    (mj : Mem V j R.I) (h : R.rank j t) (mx : Mem V x R.D) :
    Graph.Entry V f j x ↔ R.update j x f := by
  obtain ⟨w,_,u⟩ := p t t0
  have tt := k0.down R.ord t0
  have prev : R.Earlier t f w := by
    intro l r
    have ll := (k0.ord R.ord).1 _ t0 _ r
    have e : R.Correct l w := by
      intro v a g
      exact u _ a (Levels.Through.trans (PairLex.member_ord R.ord tt) (.inl r) g)
    exact R.collect_earlier k0 p m ll e
  exact (R.collect_earlier k0 p m t0 u j mj h x mx).trans
    ((u t tt (.inr rfl) j mj h x mx).trans (R.depends mj tt h mx prev).symm)

theorem write_correct (k0 : Levels.Through V R.top k)
    (p : ∀ t, Mem V t k → ∃ g, Mem V g b ∧ R.Correct t g)
    (m : R.Made (R.Collect k b) f) (l : R.Made (R.Write k f) g) : R.Correct k g := by
  have record (t) (t0 : Mem V t R.top) (le : Levels.Through V k t)
      (j) (mj : Mem V j R.I) (r : R.rank j t) (x) (mx : Mem V x R.D) :
      Graph.Entry V g j x ↔ R.update j x f :=
    (l _ mj _ mx).trans ⟨fun h => h.choose_spec.2.2.2,fun h => ⟨t,t0,le,r,h⟩⟩
  intro t t0 le j mj h x mx
  refine (record _ t0 le _ mj h _ mx).trans (R.depends mj t0 h mx ?_)
  intro u b' i mi a y my
  have low := le.down (k0.ord R.ord) b'
  exact (R.collect_correct k0 p m low mi a my).trans
    (record u (k0.down R.ord low) (.inl low) _ mi a _ my).symm

end Recurrence
#print axioms Recurrence.agree
#print axioms Recurrence.write_correct
end GapStudy.GapNext

