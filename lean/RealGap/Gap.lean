import RealGap.First

/-! The head is an actual start of a real gap in the internal sense:
there is stability through the first successor and no earlier level
already contains every real of the head. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Formula Function Levels.History

theorem diagonal (M : Head.Model V) (h : Graph.Surj V f a b) :
    ∃ x, PacketTower.Below V x a ∧ ¬ Mem V x b := by
  let φ := Formula.ex 8 (.and (Graph.entry 9 0 8) (.neg (bel 0 8)))
  have m : Matrix false φ := .exists' _ rfl (.both (Pure.entry_matrix _ _ _) (.neg (.mem _ _)))
  have e : ¬ φ.free false 2 := by
    rintro ⟨_,r|r⟩
    · have b := Pure.entry_slots 9 0 8 2 r
      omega
    simp [bel,free] at r
  let σ := update (fun _ => f) 1 a
  obtain ⟨x,q⟩ := M.separate φ m e σ (fun _ _ => False)
  simp (disch := decide) only [φ,σ,Real,Graph.entry_real,bel,update_self,update_of_ne,
    ←show ∀ i j, Mem V i j = V 0 i j from fun _ _ => rfl] at q
  refine ⟨x,fun i l => ((q i).mp l).1,?_⟩
  intro n
  obtain ⟨i,u⟩ := (h.2 x).mp n
  have bad : ¬ Mem V i x := by
    intro d
    obtain ⟨_,y,v,k⟩ := (q i).mp d
    exact k ((h.1.single u v) ▸ d)
  exact bad ((q i).mpr ⟨h.1.domain u,x,u,bad⟩)

theorem missing_real (M : Ground V) (m : Mem V b M.carrier) :
    ∃ x, RealObj V x ∧ Mem V x M.carrier ∧ ¬ Mem V x b := by
  by_cases p : ∃ z, Mem V z b
  · obtain ⟨z,q⟩ := p
    let B : Old V := ⟨b,(M.old _).mpr m⟩
    let W : Old V := ⟨M.omega,M.shared⟩
    obtain ⟨f,r⟩ := M.hc W ((M.nameOmega _).mpr rfl) B ⟨⟨z,M.closed B.property q⟩,q⟩
    obtain ⟨X,h,no⟩ := diagonal M.model r
    exact ⟨X.val,fun y k => (M.numbers _).mpr (h ⟨y,M.closed X.property k⟩ k),
      (M.old _).mp X.property,no⟩
  exact ⟨M.omega,fun _ l => (M.numbers _).mpr l,(M.old _).mp M.shared,fun e => p ⟨_,e⟩⟩

theorem prior_subset (M : Ground V) (m : Mem V q M.height) (run : Runs V q g b) :
    PacketTower.Below V b M.carrier ∧
    ∃ x, RealObj V x ∧ Mem V x M.carrier ∧ ¬ Mem V x b := by
  obtain ⟨k,_,d,h,u⟩ := old_runs M.toHeadData M.vl m
  obtain rfl := (Levels.History.unique M.toHeadData run u).2
  exact ⟨M.trans _ h,missing_real M h⟩

theorem successor_sum (H : HeadData V) (n : Check.NatAt V 1 i)
    (e : Index.Plus V H.height i c) : Levels.Before V H.height c := by
  have a := (pos_sum H n (num_old H n)).mpr e
  obtain ⟨z,_,w⟩ := PacketTower.zero H
  refine ⟨sum_pos H e ((before_one H n).mpr w),?_⟩
  intro y h
  obtain ⟨r,j,k,s⟩ := a.previous h
  rcases s with l|⟨rfl,l⟩
  · have t := k.unique (old_position H ((before_one H n).mp l) k.right)
    exact .inl (t.symm ▸ k.right)
  exact .inr (one_right H n (begin_times k ((before_one H n).mp l)))

/-- Class statement about existing, internally certified levels. -/
def GapStart (H : HeadData V) :=
  Mem V H.omega H.height ∧
  (∃ g, Runs V H.height g H.carrier) ∧
  (∃ c g b, Levels.Before V H.height c ∧ Runs V c g b ∧
    ∀ x, RealObj V x → (Mem V x b ↔ Mem V x H.carrier)) ∧
  ∀ q, Mem V q H.height → ∃ g b, Runs V q g b ∧
    PacketTower.Below V b H.carrier ∧
    ∃ x, RealObj V x ∧ Mem V x H.carrier ∧ ¬ Mem V x b

theorem gap_of_layers (M : Ground V) (h : Layers M.toHeadData) :
    GapStart M.toHeadData := by
  let H := M.toHeadData
  obtain ⟨g,b,u⟩ := h.2.1 M.height M.height_ord
  obtain rfl := exact_head M u
  obtain ⟨i,p,_⟩ := Check.in_omega H 1
  obtain ⟨c,r⟩ := h.2.2.1 i (num_old H p)
  have s := successor_sum H p r
  obtain ⟨k,d,v⟩ := h.2.1 c r.2.2.1
  refine ⟨omega_below H,⟨g,u⟩,⟨c,k,d,s,v,fun _ m => same_first_reals M v s m⟩,?_⟩
  intro q m
  obtain ⟨l,e,w⟩ := h.2.1 q (PairLex.member_ord M.height_ord m)
  exact ⟨l,e,w,prior_subset M m w⟩

theorem at_cut [Nonempty U] (h : ∀ p ∈ segment 0, Valid V (fun _ => True) p) :
    Window.Products V ∧
    ∃ M : Ground V, OmegaOne M.toHeadData ∧ Layers M.toHeadData ∧
      GapStart M.toHeadData ∧ ¬ ∃ t, Index.Plus V M.height M.height t := by
  obtain ⟨prod,M,l,o,_,no⟩ := structural h
  exact ⟨prod,M,o,l,gap_of_layers M l,no⟩

#print axioms diagonal
#print axioms missing_real
#print axioms prior_subset
#print axioms successor_sum
#print axioms gap_of_layers
#print axioms at_cut
end GapStudy.RealGap
