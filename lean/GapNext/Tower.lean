import GapNext.Small

/-! Synchronizing the part of a certified history between β and β+q.
The root is its actual carrier at β. Each field is read by a bounded
relation in the ambient structure, uniformly in the internal offset. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K P R T W : U}


structure Tower (H : HeadData V) (P q : U) where
  store : Store H P
  offset : Mem V q H.height
  root : U
  L : U → U
  D : U → U
  T : U → U
  atZero : ∀ {i}, Levels.Through V q i → Index.Zero V i → L i = root
  nested : ∀ {i j}, Mem V i j → Levels.Through V q j → PacketTower.Below V (L i) (L j)
  trans : ∀ {i}, Levels.Through V q i → Head.Trans V (L i)
  step : ∀ {i j}, Levels.Before V i j → Levels.Through V q j →
    Levels.Def V (Truth.tests V) (L j) (L i) (D i) (T i)
  limit : ∀ {i}, Levels.Through V q i → ¬ Index.Zero V i → (¬∃ j, Levels.Before V j i) →
    ∀ x, Mem V x (L i) → ∃ j, Mem V j i ∧ Mem V x (L j)
  test : ∀ {i}, Levels.Through V q i → Truth.RowTest V (L i) (D i) (T i)
  inside : ∀ {i}, Levels.Through V q i → Mem V (L i) P ∧ Mem V (D i) P ∧ Mem V (T i) P
  record : ∀ {X : Type} {Γ : Set (X → U)} {i a d t : X → U},
    Term Γ i → Term Γ a → Term Γ d → Term Γ t →
    Def V Γ (fun x => Levels.Through V q (i x) ∧
      L (i x) = a x ∧ D (i x) = d x ∧ T (i x) = t x)

theorem clock_limit {L' : U → U} (A : Clock H a q c) (F : Family V c g z L')
    (m : Levels.Through V q i) (ne : ¬ Index.Zero V i) (lim : ¬∃ j, Levels.Before V j i)
    (h : Mem V x (L' (A.index i))) :
    ∃ j, Mem V j i ∧ Mem V x (L' (A.index j)) := by
  have top := A.through m
  obtain ⟨j,mj⟩ := not_forall_not.mp ne
  obtain ⟨_,_,p⟩ := F.rows _ top
  have e := (F.run.2.2.2.1 _ _ _ _ p).2.2.2.2.1
    ⟨fun f => f _ (A.monotone m mj),(A.limit m ne lim).no H (top.ord A.ord)⟩
  obtain ⟨s,t,_,_,_,r,u⟩ := (e _).mp h
  obtain rfl := F.unique r
  rcases (A.chart m s).mp t with v|⟨k,b,rfl⟩
  · have ij : Levels.Through V q j := .inl (m.down A.span mj)
    exact ⟨j,mj,F.nested H _ _ ((A.chart ij _).mpr (.inl v)) (A.through ij) _ u⟩
  exact ⟨k,b,u⟩

theorem clock_fields (A : Clock H a q c) (s : Store H P) (m : Mem V g P)
    (run : Runs V c g z) {L' D' T' : U → U}
    (atRow : ∀ i, Levels.Through V q i → Levels.Row V g (A.index i) (L' i) (D' i) (T' i))
    {i' x' d' t' : X → U}
    (p : Term Γ i') (v : Term Γ x') (w : Term Γ d') (u : Term Γ t') :
    Def V Γ (fun x => Levels.Through V q (i' x) ∧
      L' (i' x) = x' x ∧ D' (i' x) = d' x ∧ T' (i' x) = t' x) := by
  apply ((through_small (.const q) p).and
    (exists_mem (.const P) ((A.small (p.fst id) (Term.snd _ _)).and
      (row_small s.trans m (Term.snd _ _) (v.fst id) (w.fst id) (u.fst id))))).congr
  intro x
  refine and_congr_right fun h => ?_
  constructor
  · rintro ⟨j,_,e,r⟩
    change A.index (i' x)=j at e
    subst j
    exact (run.2.2.2.1 _ _ _ _ r).2.1 _ _ _ (atRow _ h)
  rintro ⟨e,f,o⟩
  have y := atRow _ h
  rw [e,f,o] at y
  exact ⟨_,(row_inside s.trans m y).1,rfl,y⟩

theorem make_tower_at (H : HeadData V) (s : Store H P) (m : Mem V g P)
    (offset : Mem V q H.height) (A : Clock H a q c) (run : Runs V c g z)
    (base : Levels.Row V g a b v t) :
    ∃ S : Tower H P q, S.root=b ∧ S.L q=z ∧
      ∀ i, Levels.Through V q i → Levels.Row V g (A.index i) (S.L i) (S.D i) (S.T i) := by
  classical
  obtain ⟨L,F⟩ := family H run
  choose d k row using fun i (t : Levels.Through V q i) => F.rows _ (A.through t)
  let D := fun i => if h : Levels.Through V q i then d i h else H.omega
  let T := fun i => if h : Levels.Through V q i then k i h else H.omega
  have atRow (i) (h : Levels.Through V q i) : Levels.Row V g (A.index i) (L (A.index i)) (D i) (T i) := by
    simp only [D,T,dif_pos h]
    exact row i h
  obtain ⟨_,_,f⟩ := run.2.2.2.2
  have top : L (A.index q) = z := by rw [A.end_eq, F.unique f]
  refine ⟨⟨s,offset,b,L ∘ A.index,D,T,?_,?_,?_,?_,?_,?_,?_,?_⟩,rfl,top,atRow⟩
  · intro i h e
    rw [comp_apply,A.zero h e,F.unique base]
  · exact fun {i j} h e => F.nested H _ _ (A.monotone e h) (A.through e)
  · exact fun {i} h => F.trans H _ (A.through h)
  · intro i j h e
    exact (run.2.2.2.1 _ _ _ _ (atRow j e)).2.2.2.2.2 _ (A.successive e h) _ _ _
      (atRow i (.inl (e.down A.span h.1)))
  · exact fun {i} h e f _ l => clock_limit A F h e f l
  · exact fun {i} h => (run.2.2.2.1 _ _ _ _ (atRow i h)).2.2.1
  · exact fun {i} h => (row_inside s.trans m (atRow i h)).2
  exact clock_fields A s m run atRow

theorem make_tower (H : HeadData V) (s : Store H P) (m : Mem V g P)
    (offset : Mem V q H.height) (sum : Index.Plus V a q c) (run : Runs V c g z)
    (base : Levels.Row V g a b v t) :
    ∃ S : Tower H P q, S.root=b ∧ S.L q=z := by
  obtain ⟨A⟩ := clock H sum
  obtain ⟨S,e,h,_⟩ := make_tower_at H s m offset A run base
  exact ⟨S,e,h⟩

namespace Tower
variable (S : Tower H P q)
include S in
theorem ord : Head.Ord V q := PairLex.member_ord H.height_ord S.offset
theorem lower {j} (m : Levels.Through V q j) : PacketTower.Below V (S.L j) (S.L q) := by
  rcases m with l|rfl
  · exact S.nested l (.inr rfl)
  exact fun _ t => t

theorem base_below {j} (m : Levels.Through V q j) : PacketTower.Below V S.root (S.L j) := by
  obtain ⟨z,_,e⟩ := PacketTower.zero H
  rcases PacketTower.compare H (PairLex.member_ord (omega_ord H) (numeral H (n:=0) e)) (m.ord S.ord) with l|rfl|l
  · rw [←S.atZero (.inl (m.down S.ord l)) e]
    exact S.nested l m
  · rw [S.atZero m e]; exact fun _ t => t
  exact (e _ l).elim

include S in
theorem origin : ∃ z, Levels.Through V q z ∧ Index.Zero V z := by
  obtain ⟨z,l,e⟩ := PacketTower.zero H
  rcases PacketTower.compare H (PairLex.member_ord (omega_ord H) l) S.ord with a|a|a
  · exact ⟨_,.inl a,e⟩
  · exact ⟨_,.inr a,e⟩
  exact (e _ a).elim

end Tower
#print axioms make_tower
#print axioms Tower.base_below
end GapStudy.GapNext

