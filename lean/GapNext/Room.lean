import RealGap.Common

/-! A transitive limit level for finite graph calculations. In addition
to pairing and adjoining one element, we need binary union. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K L P R S T W : U}


open Formula Parse

structure Store (H : HeadData V) (P : U) : Prop where
  base : Mem V H.carrier P
  trans : Head.Trans V P
  grouped : Closed V P
  unite : ∀ x y, Mem V x P → Mem V y P → ∃ u, Mem V u P ∧ ∀ i, Mem V i u ↔ Mem V i x ∨ Mem V i y

theorem join_step (h : Step V a b) (mx : Mem V x a) (my : Mem V y a) :
    ∃ u, Mem V u b ∧ ∀ z, Mem V z u ↔ Mem V z x ∨ Mem V z y := by
  have test : Matrix false (alt (bel 0 8) (bel 0 9)) :=
    .neg (.both (.neg (.mem _ _)) (.neg (.mem _ _)))
  obtain ⟨u,m,e⟩ := h.two ⟨x,mx⟩ ⟨y,my⟩ test
  refine ⟨u,m,fun z => (e z).trans ?_⟩
  simp (disch:=decide) only [EdgeCode.Sat,real_alt,Real,Truth.twoEnv,
    Truth.singletonEnv,update_self,update_of_ne,bel,inner]
  constructor
  · rintro ⟨z,rfl,p⟩
    exact p
  rintro (p|p)
  · exact ⟨⟨z,h.tr _ mx _ p⟩,rfl,.inl p⟩
  exact ⟨⟨z,h.tr _ my _ p⟩,rfl,.inr p⟩

theorem book_store (D : Book H c) (high : Mem V H.height c) (lim : Endpoint.Limit V c) :
    Store H D.last := by
  have a : Levels.Through V c c := .inr rfl
  have room := (D.space a high lim).room H
  rw [D.end_eq]
  refine ⟨?_,D.F.trans H _ a,room.closed H,?_⟩
  · have m := D.contains a high (.inr rfl)
    rwa [D.head] at m
  intro x y u v
  obtain ⟨p,q,r,h,k,t,f,s⟩ := room x y u v
  obtain ⟨w,m,e⟩ := join_step t h k
  exact ⟨w,s w (f.sub H m),e⟩

/-- No additional collection or induction. The offset ω⋅(q+1)
is old, is a limit and strictly exceeds q. -/
theorem store_above (M : Ground V) (l : Layers M.toHeadData) (x : U) :
    ∃ P, Store M.toHeadData P ∧ Mem V x P := by
  let H := M.toHeadData
  obtain ⟨one,num,_⟩ := Check.in_omega H 1
  obtain ⟨q,c,g,d,pos,r,h⟩ := ((two_blocks M num).mpr l).2 x
  obtain ⟨j,oj,s⟩ := old_succ H pos.right
  obtain ⟨u,m,t⟩ := old_product H (omega_below H) oj
  obtain ⟨z,v,_⟩ := PacketTower.zero H
  have lt := prod_right H t v q ((s _).mpr (.inr rfl))
  obtain ⟨b,k⟩ := l.2.2.1 u m
  have high := sum_pos H k lt
  have lim := sum_open k (height_open H) (prod_open t (omega_open H))
  obtain ⟨G,Z,e⟩ := l.2.1 b k.2.2.1
  obtain ⟨D,_⟩ := makeBook H e (head_at M e (.inl high))
  have earlier := PacketTower.plus_lt H ((pos_sum H num pos.right).mp pos) k lt
  refine ⟨_,book_store D high lim,?_⟩
  rw [D.end_eq]
  exact D.F.nested H _ _ earlier (.inr rfl) _ (D.congr_run (.inl earlier) r ▸ h)

theorem room_for (M : Ground V) (l : Layers M.toHeadData) (a b : U) :
    ∃ P, Store M.toHeadData P ∧ Mem V a P ∧ Mem V b P := by
  obtain ⟨z,e⟩ := (HeadBackground.base M.toHeadData).double a b
  obtain ⟨P,s,m⟩ := store_above M l z
  exact ⟨P,s,s.trans _ m _ ((e a).mpr (.inl rfl)),s.trans _ m _ ((e b).mpr (.inr rfl))⟩

theorem Store.old (h : Store H P) : PacketTower.Below V H.carrier P :=
  h.trans _ h.base

theorem Store.omega (h : Store H P) : Mem V H.omega P :=
  h.old _ ((H.old _).mp H.shared)

theorem Store.empty (h : Store H P) : ∃ z, Mem V z P ∧ Index.Zero V z := by
  obtain ⟨z,m,p⟩ := PacketTower.zero H
  exact ⟨z,h.trans _ h.omega _ m,p⟩

theorem Store.insert (h : Store H P) (mg : Mem V g P) (mx : Mem V x P) (my : Mem V y P) :
    ∃ f, Mem V f P ∧ ∀ u v, Graph.Entry V f u v ↔ Graph.Entry V g u v ∨ u=x ∧ v=y := by
  obtain ⟨p,l,t⟩ := h.grouped.pair x y mx my
  obtain ⟨f,m,e⟩ := h.grouped.add g p mg l
  refine ⟨f,m,fun u v => ?_⟩
  constructor
  · rintro ⟨z,s,r⟩
    rcases (e _).mp s with a|rfl
    · exact .inl ⟨z,a,r⟩
    exact .inr (r.injective t)
  rintro (⟨z,j,w⟩|⟨rfl,rfl⟩)
  · exact ⟨z,(e _).mpr (.inl j),w⟩
  exact ⟨p,(e _).mpr (.inr rfl),t⟩

theorem Store.join (h : Store H P) (mg : Mem V g P) (mf : Mem V f P) :
    ∃ k, Mem V k P ∧ ∀ u v, Graph.Entry V k u v ↔ Graph.Entry V g u v ∨ Graph.Entry V f u v := by
  obtain ⟨k,m,e⟩ := h.unite g f mg mf
  refine ⟨k,m,fun u v => ?_⟩
  constructor
  · rintro ⟨z,m,r⟩
    exact ((e _).mp m).imp (fun l => ⟨z,l,r⟩) (fun l => ⟨z,l,r⟩)
  rintro (⟨z,s,r⟩|⟨z,s,r⟩)
  · exact ⟨z,(e _).mpr (.inl s),r⟩
  exact ⟨z,(e _).mpr (.inr s),r⟩

#print axioms room_for
#print axioms Store.insert
#print axioms Store.join
end GapStudy.GapNext

