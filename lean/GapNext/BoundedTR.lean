import GapNext.Margin

/-! Bounded transfinite recursion derived in the two-block universe.
No instance of ambient collection or induction on arbitrary formulas
is used. The induction test searches one fixed existing history. -/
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


namespace Recurrence
variable (R : Recurrence H)
variable (S : Tower H P q) (M : Marks H q t R.top)

def Done (i : U) :=
  Levels.Through V R.top i ∧ ∃ f, Mem V f (S.L (M.d i)) ∧ R.Correct i f

theorem done_small : Def V {id} (R.Done S M) := by
  have d : Def V (up {id} id) (fun z : U × U =>
      Levels.Through V q z.2 ∧ ∃ f, Mem V f (S.L z.2) ∧ R.Correct z.1 f) := by
    refine S.read (Q:=fun z a _ _ => ∃ f, Mem V f a ∧ R.Correct z.1 f) (Term.snd _ _) ?_
    intro Y Δ π e a b l y _ _
    exact exists_mem y (R.correct_def ((e.term (ident.fst id)).fst id) (Term.snd _ _))
  apply (exists_mem (.const q) ((M.last (PacketTower.ident.fst id) (Term.snd _ id)).and d)).congr
  intro i
  constructor
  · rintro ⟨k,_,⟨h,e⟩,_,w⟩
    change M.d i = k at e
    subst k
    exact ⟨h,w⟩
  rintro ⟨h,w⟩
  have k := (M.times h).2.2.2.2
  exact ⟨_,k,⟨h,rfl⟩,.inl k,w⟩

include M in
theorem perform (root : S.root=H.carrier) {Y : Finset U}
    (params : ∀ x ∈ Y, Mem V x (S.L t))
    (p : R.Placed R.Collect Y) (u : R.Placed R.Write Y) :
    ∃ f, R.Correct R.top f := by
  suffices g : ∀ i, Levels.Through V R.top i → R.Done S M i from
    g _ (.inr rfl) |>.2.imp fun _ h => h.2
  apply PacketTower.induction H R.ord (R.done_small S M)
  intro i mi ih
  obtain ⟨a0,b0,c0,d0,high⟩ := M.times mi
  have c' := M.dom.1 _ high _ d0
  have b' := M.dom.1 _ c' _ c0
  have a' := M.dom.1 _ b' _ b0
  have step1 := S.move (.inl b') b0
  have step2 := S.move (.inl c') c0
  have step3 := S.move (.inl high) d0
  have supplied (x) (l : x ∈ Y) : Mem V x (S.L (M.a i)) := by
    rcases a0 with w|w
    · exact S.nested w (.inl a') _ (params _ l)
    exact w ▸ params _ l
  have small := mi.elim (H.height_ord.1 _ R.bound _) (fun h => h.symm ▸ R.bound)
  have ki : Mem V i (S.L (M.a i)) := S.base_below (.inl a') _
    (root.symm ▸ (H.old _).mp ((H.ordinals _).mp small).1)
  have inB := step1.up H i ki
  have ready := fun x l => step1.up H x (supplied x l)
  obtain ⟨f,mf,read⟩ := p _ _ step2 ready i _ inB (step1.holds H ki)
  obtain ⟨g,mg,w⟩ := u _ _ step3 (fun x l => step2.up H _ (ready x l)) i f (step2.up H _ inB) mf
  refine ⟨mi,g,mg,R.write_correct mi ?_ read w⟩
  intro j l
  obtain ⟨h,t,v⟩ := (ih _ l).2
  exact ⟨h,S.nested (M.prior l mi) (.inl a') _ t,v⟩

theorem solve (M : Ground V) (l : Layers M.toHeadData) (R : Recurrence M.toHeadData) :
    ∃ f, R.Correct R.top f := by
  let H := M.toHeadData
  letI : Nonempty U := ⟨H.omega⟩
  have products := Window.segment_products (segment_layers.mpr ⟨M,l⟩)
  obtain ⟨s,p,u⟩ := R.support products
  obtain ⟨t,b,g,z,k,a,q,d⟩ := support_time M l s
  obtain ⟨c,mc,mt,⟨B⟩⟩ := marks H k R.bound
  obtain ⟨P,S,v,e⟩ := extend_support M l mc (.inl mt) a q
  exact R.perform S B v (fun x m => e.symm ▸ d x m) p u

theorem total_history (M : Ground V) (l : Layers M.toHeadData) (R : Recurrence M.toHeadData) :
    ∃ f, ∀ i, Mem V i R.I → ∀ x, Mem V x R.D → (Graph.Entry V f i x ↔ R.update i x f) := by
  obtain ⟨f,p⟩ := R.solve M l
  refine ⟨f,?_⟩
  intro i mi x mx
  obtain ⟨t,r,s⟩ := R.total i mi
  exact p t r (.inl r) i mi s x mx

end Recurrence

#print axioms Recurrence.perform
#print axioms Recurrence.solve
#print axioms Recurrence.total_history
end GapStudy.GapNext

