import RealGap.Obstruction
import Bridge.Restrict

/-! All positive-dimensional thin theories and all bare theories with
two or more blocks have a common *first-order* gap-start consequence.
The outer exhaustion axiom is unnecessary for this particular result. -/

namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Levels.History Function Formula
variable {n : ℕ}

theorem gap_from_run (M : Ground V) (run : Runs V c g b) (m : Mem V M.height c) :
    GapStart M.toHeadData := by
  let H := M.toHeadData
  obtain ⟨_,_,head⟩ := head_at M run (.inl m)
  obtain ⟨k,_,h⟩ := Levels.History.restrict H run head
  obtain ⟨s,t,u⟩ := PacketTower.succ H run.1 m
  obtain ⟨B,_,_,row⟩ := run.2.2.1 s t
  obtain ⟨w,_,p⟩ := Levels.History.restrict H run row
  refine ⟨omega_below H,⟨k,h⟩,⟨s,w,B,u,p,fun _ r => same_first_reals M p u r⟩,?_⟩
  intro q l
  obtain ⟨_,_,_,_,r⟩ := old_runs H M.vl l
  exact ⟨_,_,r,prior_subset M l r⟩

theorem gap_on_open (M : Ground V) (s : NoBound M.toHeadData (n+2)) :
    GapStart M.toHeadData := by
  let H := M.toHeadData
  have b : NoBound H 2 := fun j l => s j (by omega)
  obtain ⟨i,r,_⟩ := Check.in_omega H 1
  have all := (one_instance M (n:=0) r).2.1.mp b
  obtain ⟨p,h⟩ := all _ (omega_below H)
  obtain ⟨t,v,D,_⟩ := unroll M (n:=0) r h (omega_below H)
  obtain ⟨z,l,_⟩ := PacketTower.zero H
  exact gap_from_run M D.F.run (sum_pos H ((pos_sum H r v.right).mp v) l)

theorem gap_thin {ex : Bool} (M : Universe Truth.checks n ex V) : GapStart M.toHeadData := by
  let H := M.toHeadData
  let W : Ground V := ⟨H,M.ac,M.hc,M.vl,M.no⟩
  obtain ⟨z,_,num⟩ := Check.in_omega H 0
  obtain ⟨D,_⟩ := PacketTower.all M ⟨z,num⟩
  obtain ⟨w,e⟩ := word_exists H n
  obtain ⟨_,i,m,_⟩ := D.rank z (.inr rfl) e
  exact gap_from_run W D.run (D.run.1.1 _ (D.stage i m).2 _ (D.stage i m).1)

namespace Syntax
variable {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop}

/-- Slots 3, 4 and 5 are the named a, A and ω. -/
def anchor : Formula := .ex 0 (.ex 1 (.ex 2 (.and (.eq 0 3)
  (.and (.eq 2 4) (Levels.history Truth.checks)))))

def stable : Formula := .ex 0 (.ex 1 (.ex 2 (.and (Levels.before 3 0)
  (.and (Levels.history Truth.checks) (.all 6 (.imp (Reduct.subset 6)
    (iffF (bel 6 2) (bel 6 4))))))))

def misses : Formula := .all 0 (.imp (bel 0 3)
  (.ex 1 (.ex 2 (.and (Levels.history Truth.checks)
    (.and (.all 6 (.imp (bel 6 2) (bel 6 4)))
      (.ex 6 (.and (Reduct.subset 6) (.and (bel 6 4) (.neg (bel 6 2))))))))))

def start : Formula := .ex 3 (.ex 4 (.ex 5 (.and (tag 5 3) (.and (tag 3 4)
  (.and (tag 7 5) (.and (bel 5 3) (.and anchor (.and stable misses))))))))

theorem start_first : start.firstOrder := by
  simp [start,anchor,stable,misses,Formula.all,Formula.imp,tag,bel,iffF,Reduct.subset,
    Reduct.number,Levels.before,alt,firstOrder,Levels.history_first]

theorem real_six : (Reduct.subset 6).Real V D σ ζ ↔ RealObj V (σ 6) :=
  Reduct.subset_real V σ 2

theorem start_real (H : HeadData V) : start.Real V D σ ζ ↔ GapStart H := by
  simp (disch := decide) only [start,anchor,stable,misses,tag,real_all,real_imp,real_iffF,
    Levels.history_real (Truth.checked _),Levels.before_real,real_six,Real,bel,
    update_self,update_of_ne]
  constructor
  · rintro ⟨a,b,c,d,e,f,w,⟨u,g,y,rfl,rfl,r⟩,h,l⟩
    obtain rfl := (H.nameHeight _).mp d
    obtain rfl := (H.nameA _).mp e
    obtain rfl := (H.nameOmega _).mp f
    exact ⟨w,⟨g,r⟩,h,l⟩
  rintro ⟨p,⟨g,h⟩,m,q⟩
  exact ⟨_,_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,(H.nameOmega _).mpr rfl,p,⟨_,g,_,rfl,rfl,h⟩,m,q⟩

theorem derives {Γ : Set Formula} (pure : ∀ p ∈ Γ, p.firstOrder)
    (f : ∀ {U : Type} [Nonempty U] {V : ℕ → U → U → Prop},
      (∀ p ∈ Γ, Valid V (fun _ => True) p) → ∃ H : HeadData V, GapStart H) :
    Derives (Readback.thin ∅) Γ start := by
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ W D non _ h
  obtain ⟨H,q⟩ := f (V:=W) (fun p e => (Defined.pure_valid non (pure p e)).mp (h p e))
  exact fun _ _ _ => (start_real H).mpr q

theorem open_derives (n : ℕ) : Derives (Readback.thin ∅) (loose n) start := by
  apply derives (fun _ b => loose_pure b)
  intro U _ W h
  obtain ⟨M,q⟩ := (loose_models n).mp h
  exact ⟨_,gap_on_open M q⟩

theorem bare_derives (n : ℕ) :
    Derives (Readback.thin ∅) (minus (n+2)) start ∧
    Derives (Readback.thin ∅) (plus (n+2)) start := by
  have h := (between n start).2 (open_derives n)
  exact ⟨h,(Bare.Reglue.sentences (by omega : 0<n+2) start).mp h⟩

theorem thin_derives (ex : Bool) (n : ℕ) :
    Derives (Readback.thin ∅) (Thin.theory ex n) start := by
  apply derives (fun _ b => Sentences.first b)
  intro U _ W h
  obtain ⟨M⟩ := (model_iff (V:=W)).mp h
  exact ⟨_,gap_thin M⟩

theorem window_derives (n : ℕ) :
    Derives (Readback.thin ∅) (Window.single n) start := by
  apply derives (fun _ b => Window.single_first b)
  intro U _ W h
  obtain ⟨M⟩ := (base_iff (V:=W)).mp (fun p e => h _ (.inl e))
  have s := (Window.valid M.toHeadData n).mp (h _ (.inr rfl))
  obtain ⟨c,D,i,u,v,_⟩ := Window.some_level s M.height
  exact ⟨_,gap_from_run M D.F.run (D.F.run.1.1 _ u _ v)⟩

end Syntax

#print axioms gap_from_run
#print axioms gap_on_open
#print axioms gap_thin
#print axioms Syntax.start_real
#print axioms Syntax.open_derives
#print axioms Syntax.bare_derives
#print axioms Syntax.thin_derives
#print axioms Syntax.window_derives
end GapStudy.RealGap
