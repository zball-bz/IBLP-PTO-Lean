import Carry.BareExhaust

/-! The height and the exhaustion condition in the original language.
For the open theory adding exhaustion is WO conservative. -/

namespace OmegaY.PTO.Gap.Thin.Bare.Reglue
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Reduct Formula Function BoundedDef PacketTower
open _root_.OmegaY.PTO.Gap.Thin.Canonical
variable {U X : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)}
  {H : HeadData V} {a b c d h i j k l o p q r s t u v w x y z : U}


open Levels.History
variable {n : ℕ} {R : U} {φ : Formula}

theorem all_positions (M : Ground V) (s : Check.Succ V R u)
    (num : Check.NatAt V (n+1) R) (e : Each M.toHeadData R)
    (l : Mem V i u) (m : Mem V j M.height) :
    ∃ t, Pos M.toHeadData i j t := by
  obtain ⟨x,d,k⟩ := height_open M.toHeadData _ m
  obtain ⟨p,h⟩ := e _ k
  obtain ⟨t,w,D,_⟩ := unroll M num h k
  obtain ⟨B⟩ := Endpoint.Block.ofPrefix w.cert
  obtain ⟨r,f⟩ := B.total i j ⟨m,((s _).mp l).imp_right (fun a => ⟨a,d⟩)⟩
  exact ⟨_,pos_of_row B w.left w.right f⟩

theorem exhausted_iff (M : Ground V) (s : Check.Succ V R u)
    (num : Check.NatAt V (n+1) R) (e : Each M.toHeadData R) :
    Exhaust M.toHeadData R ↔ Constructible Truth.checks V ∧
      LocalHist V ∧ ∀ t, Head.Ord V t ↔ InRange M.toHeadData u t := by
  let H := M.toHeadData
  refine ⟨fun l => ⟨l.vl,Exhaust.lc M l num,fun _ => Exhaust.addresses M l num s⟩,?_⟩
  rintro ⟨vl,_,all⟩ x
  obtain ⟨t,g,d,r,l⟩ := vl x
  rw [Truth.local_exact] at r
  obtain ⟨i,j,h,v⟩ := (all _).mp r.1
  obtain ⟨q,f,mq⟩ := height_open H _ v.right
  obtain ⟨p,a⟩ := e q mq
  obtain ⟨c,b,D,_⟩ := unroll M num a mq
  have m := v.lt b (((s i).mp h).imp_right (fun y => ⟨y,f⟩))
  refine ⟨_,_,_,_,b,D.F.run,?_⟩
  rw [D.end_eq]
  exact D.F.nested H _ _ m (.inr rfl) _ (D.congr_run (.inl m) r ▸ l)

theorem exhausted_failure (M : Ground V) (num : Check.NatAt V (n+1) R)
    (h : Exhaust M.toHeadData R) (e : Each M.toHeadData R) :
    ¬CollectAt M.toHeadData R := by
  let S : Chain V n := ⟨M,R,num,e⟩
  intro w
  obtain ⟨z,f⟩ := w e
  obtain ⟨q,c,g,d,v,r,m⟩ := h z
  obtain ⟨D,rfl⟩ := makeBook M.toHeadData r (head_at M r (pos_cut v num))
  have k : S.Stage q c D.last := ⟨v,D,rfl⟩
  obtain ⟨p,mp,t,l,a⟩ := f q v.right
  obtain rfl := v.unique (a.read v.left v.right)
  exact irreflexive S.head _ ((k.trace _).mpr ⟨k.trans _ (k.trans _ m _ mp) _ l,v.rank⟩)

namespace Syntax
def coverAx (n : ℕ) : Formula :=
  .all 31 (.ex 17 (.ex 23 (.ex 29 (.ex 0 (.ex 1 (.ex 2
    (.and (tag 5 17) (.and (Check.numeral (n+1) 23) (.and (bel 29 17)
      (.and initialChart (.and (Levels.history Truth.checks) (bel 31 2))))))))))))
theorem cover_first (n : ℕ) : (coverAx n).firstOrder := by
  simp [coverAx,Formula.all,tag,bel,firstOrder,Check.numeral_first,prefixM.first,
    (Levels.Syntax.history_matrix Truth.checks).first]
theorem cover_valid (H : HeadData V) (num : Check.NatAt V (n+1) R) :
    Valid V (fun _ => True) (coverAx n) ↔ Exhaust H R := by
  have one (σ : ℕ → U) (ζ) : (coverAx n).Real V (fun _ => True) σ ζ ↔ Exhaust H R := by
    simp (disch := decide) only [coverAx,real_all,Real,tag,Check.numeral_real,bel,chart_real,
      Levels.history_real (Truth.checked _),update_self,update_of_ne]
    constructor
    · intro s x
      obtain ⟨a,b,q,t,g,d,l,e,m,p,r,v⟩ := s x
      obtain rfl := (H.nameHeight _).mp l
      obtain rfl := Check.unique H _ e num
      exact ⟨q,t,g,d,⟨num_old H e,m,p⟩,r,v⟩
    intro s x
    obtain ⟨q,t,g,d,p,r,v⟩ := s x
    exact ⟨_,_,q,t,g,d,(H.nameHeight _).mpr rfl,num,p.right,p.cert,r,v⟩
  exact ⟨fun f => (one _ _).mp (f (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial)),
    fun f σ ζ _ => (one σ ζ).mpr f⟩
end Syntax

def segment (n : ℕ) : Set Formula := insert (Syntax.coverAx n) (loose n)

theorem segment_pure (h : φ ∈ segment n) : φ.firstOrder := by
  rcases h with rfl|h
  · exact Syntax.cover_first _
  exact loose_pure h

theorem exact_segment (n : ℕ) (Q : Declared.Order) :
    proves (segment n) Q ↔ proves (loose n) Q := by
  constructor
  · intro d
    apply (loose_iff_holds n Q).mpr
    intro U V M s
    obtain ⟨R,r,_⟩ := Check.in_omega M.toHeadData (n+1)
    let S : Chain V n := ⟨M,R,r,(one_instance M r).2.1.mp s⟩
    apply S.back
    apply (valid_wo S.core Q).mp
    apply sound d (fun _ e => (Set.notMem_empty _ e).elim)
    rintro _ (rfl|h)
    · exact (Syntax.cover_valid S.core S.index).mpr S.exhaust
    exact S.counter.1 _ h
  exact transfer (fun _ h => loose_pure h) (fun _ h => segment_pure h)
    (fun v q e => v q (.inr e))

theorem segment_eq (n : ℕ) : pto (segment n)=pto (loose n) := by
  have eq : types (segment n)=types (loose n) :=
    Set.ext fun _ => exists_congr fun Q => and_congr (exact_segment n Q) Iff.rfl
  rw [pto,pto,eq]

#print axioms all_positions
#print axioms exhausted_iff
#print axioms Syntax.cover_valid
#print axioms exact_segment
#print axioms segment_eq
end OmegaY.PTO.Gap.Thin.Bare.Reglue
