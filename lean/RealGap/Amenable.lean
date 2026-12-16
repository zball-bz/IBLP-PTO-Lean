import RealGap.Gap

/-! The external truth set for the head restricts to an actual old
object on every old domain.  This lemma uses agreement for arbitrary
internally coded formulas, not just a schema for standard ones. -/

namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Levels.History Function Formula
variable {p v w s B D T : U}

theorem small_row_old (M : Ground V) (h : Runs V M.height g M.carrier)
    (l : Mem V i M.height) (r : Levels.Row V g i B D T) :
    Mem V B M.carrier ∧ Mem V D M.carrier ∧ Mem V T M.carrier := by
  obtain ⟨j,m,d,_,u⟩ := old_runs M.toHeadData M.vl l
  obtain ⟨z,e,b,t,p,q,s⟩ := (coherent M.toHeadData h u (.inl l) (.inr rfl) _ _ _).mp r
  have mb := (below_pair M.trans (M.trans _ m _ e) p).2
  obtain ⟨n,k⟩ := below_pair M.trans mb q
  exact ⟨n,below_pair M.trans k s⟩

theorem pair_truth (H : HeadData V) (p : Graph.Pair V z f v) :
    Mem V z t ↔ Graph.Entry V t f v :=
  ⟨fun m => ⟨z,m,p⟩,fun ⟨_,m,k⟩ => Val.Bounded.pair_unique H k p ▸ m⟩

theorem Match.record_agreement (M : Match H d t B D T)
    (h : Mem V z B) : Mem V z t ↔ Mem V z T := by
  constructor
  · intro m
    obtain ⟨f,v,n,p,u,_,w⟩ := M.big.2.1 z m
    obtain ⟨a,b⟩ := below_pair M.tr h p
    have b' := Skolem.tuple_back M.big.1 M.small.1 M.tr u b
    exact (pair_truth H p).mpr ((M.agreement w a v b').mp ⟨z,m,p⟩)
  intro m
  obtain ⟨f,v,n,p,u,_,w⟩ := M.small.2.1 z m
  exact (pair_truth H p).mpr ((M.agreement w (below_pair M.tr h p).1 v u).mpr ⟨z,m,p⟩)

theorem old_intersection (H : HeadData V) (a : Mem V p H.carrier) (b : Mem V t H.carrier) :
    ∃ u, Mem V u H.carrier ∧ ∀ z, Mem V z u ↔ Mem V z p ∧ Mem V z t := by
  let P : Old V := ⟨p,(H.old _).mpr a⟩
  let T : Old V := ⟨t,(H.old _).mpr b⟩
  let σ := update (fun _ => T) 1 P
  obtain ⟨u,e⟩ := H.model.separate _ (Matrix.mem 0 8)
    (by simp [bel,free]) σ (fun _ _ => False)
  simp (disch := decide) only [Real,σ,update_self,update_of_ne,bel] at e
  refine ⟨u.val,(H.old _).mp u.property,?_⟩
  intro z
  constructor
  · intro l
    exact (e ⟨z,H.closed u.property l⟩).mp l
  intro l
  exact (e ⟨z,H.closed P.property l.1⟩).mpr l

theorem truth_trace (M : Ground V) (h : Runs V M.height g M.carrier)
    (r : Truth.RowTest V M.carrier d t) (a : Mem V p M.carrier) :
    ∃ u, Mem V u M.carrier ∧ ∀ z, Mem V z u ↔ Mem V z p ∧ Mem V z t := by
  obtain ⟨δ,B,D,T,_,l,w,q,m⟩ := reflect_head M h r (omega_below M.toHeadData) a
  have toA := (small_row_old M h l q).2.2
  obtain ⟨s,o,b⟩ := old_intersection M.toHeadData a toA
  exact ⟨s,o,fun z => (b z).trans (and_congr_right fun v =>
    (m.record_agreement (m.tr _ w _ v)).symm)⟩

theorem old_image (h : Head.Model V) (a b f : U) :
    ∃ s, ∀ y, Mem V y s ↔ Mem V y a ∧ ∃ i, Mem V i b ∧ Graph.Entry V f i y := by
  let φ := Formula.ex 8 (.and (bel 8 9) (Graph.entry 10 8 0))
  have m : Matrix false φ := .exists' _ rfl (.both (.mem _ _) (Pure.entry_matrix _ _ _))
  have l : ¬φ.free false 2 := by
    rintro ⟨_,w|w⟩
    · simp [bel,free] at w
    have k := Pure.entry_slots 10 8 0 2 w
    omega
  let σ := update (update (fun _ => f) 9 b) 1 a
  obtain ⟨s,w⟩ := h.separate φ m l σ (fun _ _ => False)
  simp (disch := decide) only [φ,σ,Real,Graph.entry_real,bel,update_self,update_of_ne,
    ←show ∀ i j, Mem V i j = V 0 i j from fun _ _ => rfl] at w
  exact ⟨s,w⟩

def Preserves (H : HeadData V) :=
  ∀ p, Mem V p H.carrier → ∀ x, PacketTower.Below V x p → Mem V x H.carrier

/-- In the presence of HC, recovering only individual reals and
recovering every subset of every old object are equivalent. -/
theorem preserves_iff (M : Ground V) : Preserves M.toHeadData ↔ OldReals M.toHeadData := by
  let H := M.toHeadData
  constructor
  · exact fun h x r => h M.omega ((M.old _).mp M.shared) x ((real_is_subset H).mp r)
  intro h a m x sub
  by_cases e : ∃ z, Mem V z a
  · obtain ⟨z,q⟩ := e
    let A : Old V := ⟨a,(M.old _).mpr m⟩
    let W : Old V := ⟨M.omega,M.shared⟩
    obtain ⟨f,r⟩ := M.hc W ((M.nameOmega _).mpr rfl) A ⟨⟨z,M.closed A.property q⟩,q⟩
    have s := head_surj_outer H r
    obtain ⟨b,hb⟩ := Window.cut_set H
      (PacketTower.exists_mem (.const x) (BoundedDef.Def.entry (.const f.val)
        (PacketTower.ident.fst id) (BoundedDef.Term.snd _ id))) M.omega
    let B : Old V := ⟨b,(M.old _).mpr (h b (fun _ l => (M.numbers _).mpr ((hb _).mp l).1))⟩
    obtain ⟨c,hc⟩ := old_image M.model A B f
    have eq : c.val=x := by
      apply Check.ext H
      intro y
      constructor
      · intro v
        let Y : Old V := ⟨y,M.closed c.property v⟩
        obtain ⟨_,i,w,u⟩ := (hc Y).mp v
        obtain ⟨_,p,k,l⟩ := (hb _).mp w
        have same : y = p := s.1.single (Image.entry_part H f i Y |>.mp u) l
        exact same.symm ▸ k
      intro v
      let Y : Old V := ⟨y,M.closed A.property (sub y v)⟩
      obtain ⟨i,l⟩ := (r.2 Y).mp (sub y v)
      have w := (Image.entry_part H f i Y).mp l
      exact (hc Y).mpr ⟨sub y v,i,(hb _).mpr ⟨s.1.domain w,y,v,w⟩,l⟩
    exact eq ▸ (M.old _).mp c.property
  have eq : x = a := Check.ext H _ _ fun y => ⟨sub _,fun h => (e ⟨y,h⟩).elim⟩
  exact eq.symm ▸ m

#print axioms small_row_old
#print axioms Match.record_agreement
#print axioms truth_trace
#print axioms preserves_iff
end GapStudy.RealGap
