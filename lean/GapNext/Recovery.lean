import GapNext.Isomorphism

/-! Every subset of an old set in any layer a+q, q<a, is old.
The use of the two-block height hypothesis is confined to providing a
limit store containing the relevant history, then locating each object
on the final block. -/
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


theorem recover_in (M : Ground V) (q0 : Mem V q M.height)
    (ord : Index.Plus V M.height q c) (run : Runs V c g b)
    (s : Store M.toHeadData P) (store : Mem V g P)
    (mx : Mem V x b) (pA : Mem V p M.carrier) (sub : PacketTower.Below V x p) :
    Mem V x M.carrier := by
  let H := M.toHeadData
  have a : Levels.Through V c M.height := by
    by_cases h : Mem V M.height c
    · exact .inl h
    exact .inr (HeadClock.initial_eq H run.1 M.height_ord.1 (sum_left H ord) h).symm
  obtain ⟨v,t,row⟩ := head_at M run a
  obtain ⟨u,_,h⟩ := Levels.History.restrict H run row
  obtain ⟨S,org,last⟩ := make_tower H s store q0 ord run row
  have cl := head_closed M h
  have base : BaseOK H S.root := by
    rw [org]
    exact ⟨fun _ z => z,H.trans,(H.old _).mp H.shared,cl⟩
  have qA := (M.old _).mp ((M.ordinals _).mp q0).1
  have top : Mem V x (S.L q) := last.symm ▸ mx
  obtain ⟨z,k,w⟩ := S.named base (org.symm ▸ qA) top
  obtain ⟨y,m,i⟩ := cl.pair z p (org ▸ k) pA
  obtain ⟨L,f,l,d⟩ := choose_hull M h S org m
  obtain ⟨zB,pB⟩ := below_pair f.small.trans l i
  have endq : Levels.Through V q q := .inr rfl
  obtain ⟨x',t⟩ := f.from_left endq (f.iso endq).names top ⟨z,zB,w⟩
  obtain rfl := f.unchanged endq t pB sub
  exact M.trans _ d _ (t.right endq)

theorem recover_old_subset (M : Ground V) (h : Layers M.toHeadData)
    (q0 : Mem V q M.height) (ord : Index.Plus V M.height q c) (run : Runs V c g b)
    (mx : Mem V x b) (pA : Mem V p M.carrier) (sub : PacketTower.Below V x p) :
    Mem V x M.carrier := by
  obtain ⟨P,s,e⟩ := store_above M h g
  exact recover_in M q0 ord run s e mx pA sub

theorem recover_tail (M : Ground V) (h : Layers M.toHeadData) : OnTail M.toHeadData := by
  intro q m c a g b r x l s
  exact recover_old_subset M h m a r l ((M.old _).mp M.shared) ((real_is_subset M.toHeadData).mp s)

theorem old_reals (M : Ground V) (h : Layers M.toHeadData) : OldReals M.toHeadData :=
  (on_tail M h).mpr (recover_tail M h)

theorem no_new_subsets (M : Ground V) (h : Layers M.toHeadData) : Preserves M.toHeadData :=
  (preserves_iff M).mpr (old_reals M h)

theorem no_break (M : Ground V) (h : Layers M.toHeadData) (q : U) :
    ¬ BreakAt M.toHeadData q :=
  fun e => (RealGap.no_break M h).mp (old_reals M h) ⟨q,e⟩

theorem recover_proved : Derives (Readback.thin ∅) RealGap.cut RealGap.recover :=
  recovery_iff.mpr (fun M h => recover_tail M h)

theorem all_sentences (p : Formula) :
    Derives (Readback.thin ∅) RealGap.tw p ↔ Derives (Readback.thin ∅) (segment 0) p :=
  ((full_iff.mpr recover_proved) p).trans (RealGap.sentences p)

theorem all_models [Nonempty U] :
    (∀ p ∈ RealGap.tw, Valid V (fun _ => True) p) ↔
      (∀ p ∈ segment 0, Valid V (fun _ => True) p) := by
  rw [models_tw,segment_layers]
  exact exists_congr fun M => ⟨And.left, fun h => ⟨h,old_reals M h⟩⟩

theorem same_program (Q : Declared.Order) :
    proves RealGap.tw Q ↔ proves (loose 0) Q :=
  (all_sentences (Original.wo Q)).trans (exact_segment 0 Q)

theorem same_spectrum : types RealGap.tw = types (loose 0) :=
  Set.ext fun _ => exists_congr fun Q => and_congr (same_program Q) Iff.rfl

theorem same_pto : pto RealGap.tw = pto (loose 0) :=
  congrArg sSup same_spectrum

#print axioms recover_in
#print axioms recover_tail
#print axioms old_reals
#print axioms no_break
#print axioms recover_proved
#print axioms all_sentences
#print axioms all_models
#print axioms same_program
#print axioms same_pto
end GapStudy.GapNext

