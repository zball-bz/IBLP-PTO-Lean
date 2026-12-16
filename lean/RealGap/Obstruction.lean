import RealGap.Amenable
import Carry.BareOpen

/-! If real recovery fails, there is an actual, unique first offset
q with a new real at the successor of a+q. The offset is nonzero,
but it need not be standard. The induction uses the bounded predicate
on the rows of one supplied history, not global class induction. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Levels.History BoundedDef
variable {B C D T p s v w : U}

theorem before_succ (o : Head.Ord V c) (e : Levels.Before V t c) :
    Check.Succ V t c := by
  intro x
  refine ⟨e.2 _,?_⟩
  rintro (m|rfl)
  · exact o.1 _ e.1 _ m
  exact e.1

theorem plus_next (H : HeadData V) (h : Height H) (a : Mem V q H.height)
    (k : Index.Plus V H.height q t) (b : Levels.Before V t c) (o : Head.Ord V c) :
    ∃ u, Mem V u H.height ∧ Check.Succ V q u ∧ Index.Plus V H.height u c := by
  obtain ⟨u,l,g⟩ := old_succ H a
  obtain ⟨w,e⟩ := h.1 u l
  obtain ⟨i,n,_⟩ := Check.in_omega H 1
  have r := (pos_sum H n a).mpr k
  have p := (pos_sum H n l).mpr e
  have s : Levels.Before V t w := by
    refine ⟨r.lt p (.inr ⟨rfl,(g q).mpr (.inr rfl)⟩),?_⟩
    intro z m
    obtain ⟨α,β,t',v⟩ := p.previous m
    rcases v with f|⟨rfl,v⟩
    · exact .inl (t'.lt r (.inl f))
    rcases (g β).mp v with r'|rfl
    · exact .inl (t'.lt r (.inr ⟨rfl,r'⟩))
    exact .inr (t'.unique r)
  have eq := Check.ext H w c (fun j => (before_succ p.rank s j).trans (before_succ o b j).symm)
  exact ⟨u,l,g,eq ▸ e⟩

def Safe (H : HeadData V) (B : U) :=
  ∀ x, Mem V x B → PacketTower.Below V x H.omega → Mem V x H.carrier

def BreakAt (H : HeadData V) (q : U) :=
  Mem V q H.height ∧ (∃ z, Mem V z q) ∧
  ∃ t c u g B D T C x, Index.Plus V H.height q t ∧ Levels.Before V t c ∧
    Mem V u H.height ∧ Check.Succ V q u ∧ Index.Plus V H.height u c ∧
    Runs V c g C ∧ Levels.Row V g t B D T ∧
    PacketTower.Below V H.carrier B ∧ Safe H B ∧
    Mem V x C ∧ RealObj V x ∧ ¬Mem V x H.carrier

theorem safe_small (H : HeadData V) :
    Def V (up {id} id) (fun z : U × U => Safe H z.2) :=
  forall_mem (Term.snd _ id)
    ((PacketTower.sub (Term.snd _ id) (.const H.omega)).imp
      (Def.mem (Term.snd _ id) (.const H.carrier)))

theorem no_break (M : Ground V) (h : Layers M.toHeadData) :
    OldReals M.toHeadData ↔ ¬∃ q, BreakAt M.toHeadData q := by
  let H := M.toHeadData
  constructor
  · rintro r ⟨_,_,_,_,_,_,_,_,_,_,_,x,_,_,_,_,_,_,_,_,_,_,a,b⟩
    exact b (r x a)
  intro no x real
  obtain ⟨c,g,z,run,m⟩ := h.1 x
  rw [Truth.local_exact] at run
  obtain ⟨L,F⟩ := family H run
  obtain ⟨_,_,e⟩ := F.run.2.2.2.2
  suffices s : ∀ i, Levels.Through V c i → Safe H (L i) from
    s _ (.inr rfl) x (F.unique e ▸ m) ((real_is_subset H).mp real)
  apply F.process H (Q:=fun _ v => Safe H v) (safe_small H)
  intro i k ih y my ry
  obtain ⟨v,t,p⟩ := F.rows i k
  obtain ⟨_,_,_,vac,lim,_⟩ := F.run.2.2.2.1 _ _ _ _ p
  by_cases a : Levels.Vacant V i
  · exact (vac a _ my).elim
  by_cases s : ∃ j, Levels.Before V j i
  · obtain ⟨j,b⟩ := s
    obtain ⟨g',cut,r⟩ := Levels.History.restrict H F.run p
    have o := k.ord F.run.1
    have yR := (real_is_subset H).mpr ry
    rcases PacketTower.compare H (PairLex.member_ord o b.1) M.height_ord with low|rfl|high
    · rcases PacketTower.compare H o M.height_ord with w|rfl|w
      · exact (prior_subset M w r).1 _ my
      · exact exact_head M r ▸ my
      rcases b.2 _ w with u|u
      · exact (irreflexive H _ (M.height_ord.1 _ low _ u)).elim
      exact (irreflexive H _ (u ▸ low)).elim
    · exact first_real M r b my yR
    obtain ⟨q,n,sq⟩ := (h.2.2.2 j (PairLex.member_ord o b.1)).resolve_left (fun w =>
      irreflexive H _ (M.height_ord.1 _ w _ high))
    have nz : ∃ z, Mem V z q := by
      by_contra! none
      obtain ⟨one,oneN,_⟩ := Check.in_omega H 1
      have pos := (pos_sum H oneN n).mpr sq
      have eq := one_right H oneN (begin_times pos none)
      exact irreflexive H _ (eq ▸ high)
    obtain ⟨u,l,a,sc⟩ := plus_next H h.2.2 n sq b o
    obtain ⟨d,w,prior⟩ := F.rows _ (.inl (k.down F.run.1 b.1))
    have ma : Levels.Through V c M.height := .inl (k.down F.run.1 (o.1 _ b.1 _ high))
    obtain ⟨_,_,atHead⟩ := head_at M F.run ma
    have below : PacketTower.Below V M.carrier (L j) := by
      rw [F.unique atHead]
      exact F.nested H _ _ high (.inl (k.down F.run.1 b.1))
    by_contra bad
    exact no ⟨q,n,nz,j,i,u,g',L j,d,w,L i,y,sq,b,l,a,sc,r,
      (cut.same (.inl b.1) _ _ _).mp prior,below,ih _ b.1,my,yR,bad⟩
  obtain ⟨j,l,_,_,_,q,n⟩ := (lim ⟨a,s⟩ y).mp my
  exact ih j l y (F.unique q ▸ n) ry

theorem BreakAt.forbid_later (H : HeadData V) (p : BreakAt H i) (r : BreakAt H j)
    (e : Mem V i j) : False := by
  obtain ⟨_,_,t,c,u,g,_,_,_,C,x,d,_,e_for_u,s,sum,run,_,_,_,m,a,no⟩ := p
  obtain ⟨_,_,t',c',_,g',B,D,T,_,_,d',b,_,_,_,run',row,_,safe,_⟩ := r
  have l : Levels.Through V t' c := by
    by_cases eq : u=j
    · subst j
      obtain ⟨R,n,_⟩ := Check.in_omega H 1
      exact .inr (((pos_sum H n e_for_u).mpr sum).unique ((pos_sum H n e_for_u).mpr d'))
    have w := (PacketTower.smaller H d'.2.1 sum.2.1 (fun h =>
      ((s j).mp h).elim (fun t => irreflexive H _ (d'.2.1.1 _ e _ t)) (fun a => irreflexive H _ (a ▸ e))))
    have lt : Mem V u j := by
      by_contra h
      exact eq (HeadClock.initial_eq H d'.2.1 sum.2.1.1 w h).symm
    exact .inl (PacketTower.plus_lt H sum d' lt)
  obtain ⟨L,F⟩ := family H run'
  obtain ⟨_,_,z⟩ := run.2.2.2.2
  have m' := (coherent H run run' (.inr rfl) (Levels.Through.trans run'.1 (.inl b.1) l) _ _ _).mp z
  have inB : Mem V x B := by
    rw [F.unique row]
    rw [F.unique m'] at m
    rcases l with w|rfl
    · exact F.nested H _ _ w (.inl b.1) _ m
    exact m
  exact no (safe x inB ((real_is_subset H).mp a))

theorem unique_break (H : HeadData V) (p : BreakAt H i) (r : BreakAt H j) : i=j := by
  rcases PacketTower.compare H (PairLex.member_ord H.height_ord p.1)
      (PairLex.member_ord H.height_ord r.1) with h|h|h
  · exact (p.forbid_later H r h).elim
  · exact h
  exact (r.forbid_later H p h).elim

theorem bad_iff (M : Ground V) (h : Layers M.toHeadData) :
    ¬OldReals M.toHeadData ↔ ∃! q, BreakAt M.toHeadData q := by
  rw [no_break M h,not_not]
  exact ⟨fun ⟨q,p⟩ => ⟨q,p,fun _ r => unique_break M.toHeadData r p⟩,ExistsUnique.exists⟩

#print axioms plus_next
#print axioms no_break
#print axioms unique_break
#print axioms bad_iff
end GapStudy.RealGap
