import RealGap.Elementary

/-! First successor recovery. For every definition over the old head
whose extension is contained in a fixed old set, the extension itself
is old. The ambient model need not have a standard number sort. -/

namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Levels.History
variable {B D T v w n m p s : U}

theorem head_closed (M : Ground V) (h : Runs V M.height g M.carrier) : Closed V M.carrier :=
  Skolem.limit_closed M.toHeadData h (omega_below M.toHeadData) (height_open M.toHeadData)

/-- Reflect the entire internal truth table as tested on small formulas
and small assignments. A parameter p can include any finite list of
old objects. The ordinal j is an arbitrary prescribed lower bound. -/
theorem reflect_head (M : Ground V) (h : Runs V M.height g M.carrier)
    (row : Truth.RowTest V M.carrier d t) (j0 : Mem V j M.height) (p0 : Mem V p M.carrier) :
    ∃ δ B D T, Mem V j δ ∧ Mem V δ M.height ∧ Mem V p B ∧
      Levels.Row V g δ B D T ∧ Match M.toHeadData d t B D T := by
  let H := M.toHeadData
  have ha := head_closed M h
  obtain ⟨u,l,a⟩ := ha.pair M.omega p ((M.old _).mp M.shared) p0
  obtain ⟨δ,B,jd,r,q,f,ba,b,tr,⟨k,run⟩,e⟩ := Skolem.closure M
    (F:=fun _ : Unit => AskTruth H d t) (fun _ => ask_small H d t) j0 l
  obtain ⟨w,pb⟩ := below_pair tr b a
  obtain ⟨D,T,fin⟩ := run.2.2.2.2
  have old := (coherent H run h (.inr rfl) (.inl r) _ _ _).mp fin
  exact ⟨δ,B,D,T,jd,r,pb,old,row,(run.2.2.2.1 _ _ _ _ fin).2.2.1,
    M.trans _ ba,tr,w,Skolem.limit_closed H run q f,e ()⟩

/-- Recompute an arbitrary internally coded definition at a smaller
limit carrier, then use one Def step below the old head. -/
theorem old_extension (M : Ground V) (h : Runs V M.height g M.carrier)
    (row : Truth.RowTest V M.carrier d t)
    (legal : Levels.Legal V (Truth.tests V) M.carrier d f v)
    (defn : Levels.Defines V (Truth.tests V) M.carrier d t f v x)
    (p0 : Mem V p M.carrier) (sub : PacketTower.Below V x p) :
    Mem V x M.carrier := by
  let H := M.toHeadData
  have cl := head_closed M h
  obtain ⟨_,_,_,_,well⟩ := legal.2
  obtain ⟨f',_,rfl,_,_⟩ := Parse.well_old H well
  have vin := Skolem.tuples_in H M.trans ((M.old _).mp M.shared) cl row.1 legal.1
  obtain ⟨z,m,a⟩ := cl.pair _ _ ((M.old _).mp f'.property) vin
  obtain ⟨w,k,b⟩ := cl.pair _ _ p0 m
  obtain ⟨δ,B,D,T,_,u,wB,r,Q⟩ := reflect_head M h row (omega_below H) k
  obtain ⟨pB,zB⟩ := below_pair Q.tr wB b
  obtain ⟨fB,vB⟩ := below_pair Q.tr zB a
  have small := Q.restrict legal defn fB vB (fun _ q => Q.tr _ pB _ (sub _ q))
  have lim : Endpoint.Limit V M.height := height_open H
  obtain ⟨s,l,y⟩ := lim.succ H M.height_ord u
  obtain ⟨c,e,U,fr⟩ := h.2.2.1 s (.inl l)
  have step := (h.2.2.2.1 _ _ _ _ fr).2.2.2.2.2 δ y _ _ _ r
  obtain ⟨Y,mY,rY⟩ := step.2 _ _ (Q.legal legal vB)
  have eY := Check.ext H _ _ (fun i => (small i).trans (rY i).symm)
  obtain ⟨L,F⟩ := PacketTower.family H h
  obtain ⟨_,_,endRow⟩ := h.2.2.2.2
  have eq := F.unique endRow
  rw [eY,eq]
  exact F.nested H _ _ l (.inr rfl) Y (F.unique fr ▸ mY)

theorem after_head (M : Ground V) (h : Runs V c g b)
    (step : Levels.Before V M.height c)
    (mx : Mem V x b) (p0 : Mem V p M.carrier) (sub : PacketTower.Below V x p) :
    Mem V x M.carrier := by
  let H := M.toHeadData
  obtain ⟨d,t,a⟩ := head_at M h (.inl step.1)
  obtain ⟨k,_,run⟩ := Levels.History.restrict H h a
  obtain ⟨_,_,z⟩ := h.2.2.2.2
  obtain ⟨f,v,l,r⟩ := ((h.2.2.2.1 _ _ _ _ z).2.2.2.2.2 _ step _ _ _ a).1 x mx
  exact old_extension M run (h.2.2.2.1 _ _ _ _ a).2.2.1 l r p0 sub

theorem first_real (M : Ground V) (h : Runs V c g b)
    (step : Levels.Before V M.height c)
    (mx : Mem V x b) (xr : RealObj V x) : Mem V x M.carrier :=
  after_head M h step mx ((M.old _).mp M.shared) ((real_is_subset M.toHeadData).mp xr)

theorem same_first_reals (M : Ground V) (h : Runs V c g b)
    (step : Levels.Before V M.height c) (xr : RealObj V x) :
    Mem V x b ↔ Mem V x M.carrier := by
  refine ⟨fun m => first_real M h step m xr,?_⟩
  obtain ⟨_,_,r⟩ := head_at M h (.inl step.1)
  obtain ⟨_,_,w⟩ := h.2.2.2.2
  obtain ⟨L,F⟩ := PacketTower.family M.toHeadData h
  rw [F.unique w,F.unique r]
  exact F.nested M.toHeadData _ _ step.1 (.inr rfl) _

#print axioms reflect_head
#print axioms old_extension
#print axioms after_head
#print axioms first_real
#print axioms same_first_reals
end GapStudy.RealGap
