import GapNext.BoundedTR

/-! An internal transitive relation with the minimum property on an old
domain has a rank in the old head. The image construction specializes
the method of OneYTruth/Gap/PairInitial.lean, WO-PTO-Lean b4dc246,
Apache-2.0. Only the head uses replacement. -/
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


variable {E₁ : U → U → Prop} {step : U → U → U → Prop}

def TransitiveOn (V : ℕ → U → U → Prop) (I : U) (E : U → U → Prop) :=
  ∀ i j k, Mem V i I → Mem V j I → Mem V k I → E i j → E j k → E i k

def Minima (V : ℕ → U → U → Prop) (I : U) (E : U → U → Prop) :=
  ∀ s, PacketTower.Below V s I → (∃ i, Mem V i s) →
    ∃ i, Mem V i s ∧ ∀ j, Mem V j s → ¬ E j i

def Causal (V : ℕ → U → U → Prop) (I D : U)
    (E : U → U → Prop) (step : U → U → U → Prop) :=
  ∀ i, Mem V i I → ∀ x, Mem V x D → ∀ f g,
    (∀ j, Mem V j I → E j i → ∀ y, Mem V y D → (Graph.Entry V f j y ↔ Graph.Entry V g j y)) →
    (step i x f ↔ step i x g)

theorem rank_image (M : Head.Model V) (m : SetRank.Min V A r)
    (u : TransitiveOn V A (Graph.Entry V r)) :
    ∃ d, Head.Ord V d ∧ ∀ z, Mem V z d ↔ ∃ x, SetRank.Value V A r x z := by
  have tr {i y} (a : SetRank.Value V A r i y) : Head.Trans V y := by
    intro k b z c
    obtain ⟨j,n,v,t⟩ := (a.predecessors M m _).mp b
    obtain ⟨x,l,w,e⟩ := (t.predecessors M m _).mp c
    exact (a.predecessors M m z).mpr ⟨x,l,u x j i l n a.mem w v,e⟩
  have ax := M.replace _ (SetRank.value_matrix 1)
    (SetRank.value_fresh _ _ (by decide) (by decide) (by decide))
    (SetRank.value_fresh _ _ (by decide) (by decide) (by decide))
    (SetRank.marked A r) (fun _ _ => False)
  simp (disch := decide) only [SetRank.marked,SetRank.value_real,update_self,update_of_ne] at ax
  obtain ⟨a,h⟩ := ax (fun x p => by
    obtain ⟨y,t⟩ := SetRank.total M m p
    exact ⟨y,fun z => ⟨fun l => SetRank.unique M m l t,fun l => l.symm ▸ t⟩⟩)
  have e (z) : Mem V z a ↔ ∃ x, SetRank.Value V A r x z :=
    (h z).trans (exists_congr fun _ => and_iff_right_of_imp fun t => t.mem)
  refine ⟨a,⟨?_,?_⟩,e⟩
  · intro z l k t
    obtain ⟨_,d⟩ := (e _).mp l
    obtain ⟨j,_,_,a⟩ := (d.predecessors M m _).mp t
    exact (e _).mpr ⟨j,a⟩
  intro z l
  obtain ⟨_,d⟩ := (e _).mp l
  exact tr d

theorem old_relation (M : Ground V) (l : Layers M.toHeadData) (a : Old V)
    (d : HeadClock.Small₂ V E₁) :
    ∃ r : Old V, ∀ x y : Old V, Graph.Entry (part V) r x y ↔
      Mem (part V) x a ∧ Mem (part V) y a ∧ E₁ x.val y.val := by
  let H := M.toHeadData
  obtain ⟨b,h⟩ := TestGraphs.product M.model a a
  have test : Def V {id} (fun z => ∃ x, Mem V x a.val ∧ ∃ y, Mem V y a.val ∧
      Graph.Pair V z x y ∧ E₁ x y) :=
    exists_mem (.const _) (exists_mem (.const _)
      ((PacketTower.pair ((ident.fst id).fst id) ((Term.snd _ id).fst id) (Term.snd _ id)).and
        (d ((Term.snd _ id).fst id) (Term.snd _ id))))
  obtain ⟨r,p⟩ := Window.cut_set H test b.val
  have old := no_new_subsets M l b.val ((M.old _).mp b.property) r (fun _ e => ((p _).mp e).1)
  let R : Old V := ⟨r,(H.old _).mpr old⟩
  refine ⟨R,?_⟩
  intro x y
  constructor
  · rintro ⟨z,t,g⟩
    obtain ⟨_,u,e,v,k,w,d⟩ := (p z.val).mp t
    obtain ⟨rfl,rfl⟩ := ((Image.pair_part H _ _ _).mp g).injective w
    exact ⟨e,k,d⟩
  rintro ⟨u,v,k⟩
  obtain ⟨z,e⟩ := Image.pair H.model x y
  exact ⟨z,(p _).mpr ⟨(h z).mpr ⟨x,u,y,v,e⟩,x.val,u,y.val,v,(Image.pair_part H _ _ _).mp e,k⟩,e⟩

/-- I can be any old set. No enumeration of the target D is needed. -/
theorem recursion (M : Ground V) (l : Layers M.toHeadData) (m : Mem V a M.carrier)
    (d : HeadClock.Small₂ V E₁) (tr : TransitiveOn V a E₁) (wf : Minima V a E₁)
    (small : Small₃ V step) (cause : Causal V a D E₁ step) :
    ∃ f, ∀ i, Mem V i a → ∀ x, Mem V x D → (Graph.Entry V f i x ↔ step i x f) := by
  let H := M.toHeadData
  let A : Old V := ⟨a,(M.old _).mpr m⟩
  obtain ⟨r,hr⟩ := old_relation M l A d
  have t : TransitiveOn (part V) A (Graph.Entry (part V) r) := by
    intro i j k hi hj hk e f
    exact (hr i k).mpr ⟨hi,hk,tr _ _ _ hi hj hk ((hr i j).mp e).2.2 ((hr j k).mp f).2.2⟩
  have w : SetRank.Min (part V) A r := by
    rintro s u ⟨i,h⟩
    have sub : PacketTower.Below V s.val a :=
      fun _ k => u ⟨_,M.closed s.property k⟩ k
    obtain ⟨j,n,k⟩ := wf s.val sub ⟨i.val,h⟩
    let J : Old V := ⟨j,M.closed s.property n⟩
    exact ⟨J,n,fun y e p => k _ e ((hr y J).mp p).2.2⟩
  obtain ⟨f,rf⟩ := SetRank.graph M.model w
  obtain ⟨b,o,ob⟩ := rank_image M.model w t
  have total (i : U) (m : Mem V i a) :
      ∃ y, Mem V y b.val ∧ Graph.Entry V f.val i y := by
    let I : Old V := ⟨i,M.closed A.property m⟩
    obtain ⟨y,e⟩ := SetRank.total M.model w (x:=I) m
    exact ⟨y.val,(ob y).mpr ⟨I,e⟩,(Image.entry_part H f I y).mp ((rf I y).mpr e)⟩
  have rank (i y : U) (mi : Mem V i a) (my : Mem V y b.val) (e : Graph.Entry V f.val i y) :
      SetRank.Value (part V) A r ⟨i,H.closed A.property mi⟩ ⟨y,H.closed b.property my⟩ :=
    (rf _ _).mp ((Image.entry_part H f _ _).mpr e)
  let K : Recurrence H := {
    I := a, D := D, top := b.val, bound := (H.height_iff b).mpr o
    rank := Graph.Entry V f.val, update := step
    rank_def := fun h k => Def.entry (.const f.val) h k
    step_def := small
    total := total
    single := fun hi ht hu x y => congrArg Subtype.val
      (SetRank.unique M.model w (rank _ _ hi ht x) (rank _ _ hi hu y))
    depends := by
      intro j t x g h mj mt p mx u
      apply cause j mj x mx g h
      intro i mi e y my
      obtain ⟨z,r0,n⟩ := total i mi
      have m' := rank _ _ mi r0 n
      have l := (hr _ _).mpr ⟨m'.mem,(rank _ _ mj mt p).mem,e⟩
      exact u z (((rank _ _ mj mt p).predecessors M.model w _).mpr ⟨_,m'.mem,l,m'⟩) i mi n y my }
  exact K.total_history M l

#print axioms rank_image
#print axioms old_relation
#print axioms recursion
end GapStudy.GapNext

