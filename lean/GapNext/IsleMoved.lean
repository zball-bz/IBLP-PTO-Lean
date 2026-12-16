import GapNext.IslePrefix

/-! At maximal distance the tight clause survives copying since an earlier crossing would force the old terminal to lie at or before the same boundary. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}

namespace Twin
open GapStudy.GapNext.Dynamic (Point Edge depth)
open Dormant (Fire Events)
variable {s h : ℕ} {β τ : Point (s+1)}

namespace Isle
open Latch (Hazard Bottom Center minimum allWidths first second)
open Broad (Clock compile Marked)
variable {δ : ℕ}
namespace Step
variable {tight : Bool} (H : Step δ D u c k j tight)
include H

theorem unchanged (e : Hazard (u+1) D z x p) (b : p≤a) (f : a≤x) :
    ¬Score.branch (D 0) c k 0 a := by
  intro w
  have m := e.last
  rcases H.sides e with l|l
  · rcases l.lt_or_eq with l|rfl
    · have q := H.guard e.second (l.le.trans e.left) w.1
      exact q.not_ge (w.2.2.trans (H.chart.outside e l b f))
    exact w.1.ne (H.lower_cap e).1.symm
  exact (l.trans_le w.2.1).not_ge f

theorem shield (d : tight=true ∧ x=p+δ) (e : Hazard (u+1) D z x p) (b : c≤p)
    (s : Second (u+(u-c)+1) (D.copy c u k j) t)
    (l : t<old c u x) (r : 0<D.copy c u k j 0 t (old c u x))
    (m : old c u x<y) (v : y<u+(u-c)+1) : D.copy c u k j 0 t y=0 := by
  have q : c≤x := b.trans (e.left.trans e.lt.le)
  have g := H.chart.rule e
  have f : u≤old c u x := by rw [old_of_ge q];omega
  obtain ⟨i,rfl,_,a⟩ := H.old_of_large (f.trans m.le) v
  have h := (monotone c u).lt_iff_lt.mp m
  have k : ∃ j, t=old c u j := by
    rcases lt_or_ge t c with t'|t'
    · exact ⟨t,(old_of_lt t').symm⟩
    rcases lt_or_ge t u with r'|r'
    · have j := H.chart.rule (H.cross (H.prefix_second s r') t' r' q e.last r)
      have := j.endAt
      have := d.2
      omega
    obtain ⟨j,v,_⟩ := H.old_of_large r' (l.trans (m.trans v))
    exact ⟨j,v⟩
  obtain ⟨j,rfl⟩ := k
  have w := (monotone c u).lt_iff_lt.mp l
  exact Nat.eq_zero_of_not_pos fun e' => ((H.old_live (w.trans h).le).mp e').ne'
    (g.protect d (H.right_second s) w ((H.old_live w.le).mp r) h a)

theorem moved_block (e : Hazard (u+1) D z x p) (l : c≤p) :
    Block δ (u+(u-c)+1) (D.copy c u k j) (old c u z) (old c u x) (old c u p) tight := by
  have g := H.chart.rule e
  have b := l.trans e.left
  have q := b.trans e.lt.le
  have w := e.left.trans e.lt.le
  have cu := H.lt
  have r : u≤old c u p := by rw [old_of_ge l];omega
  have z' := (monotone c u).monotone w
  refine ⟨?_,?_,?_,?_,?_,?_,fun d {_} s a t {_} m v => H.shield ⟨d.1,
    by have h := d.2;rw [old_of_ge q,old_of_ge l] at h;omega⟩ e l s a t m v⟩
  · rw [old_of_ge b,old_of_ge l,old_of_ge q]
    have := g.pos
    omega
  · rw [old_of_ge q,old_of_ge l]
    have := g.endAt
    omega
  · rw [Scores.copy,Score.copy_old cu le_rfl,Score.updated,
      if_neg (fun h => H.unchanged e w le_rfl h.1),g.hi]
  · intro y p' q'
    have v : y<u+(u-c)+1 := q'.trans_lt (by rw [old_of_ge q];have := e.last;omega)
    obtain ⟨i,rfl,_⟩ := H.old_of_large (r.trans p') v
    have a := (monotone c u).le_iff_le.mp p'
    have d := (monotone c u).le_iff_le.mp q'
    rw [Scores.copy,Score.copy_old cu a,Score.updated,if_neg (fun h => H.unchanged e le_rfl w h.1),
      g.span a d]
  · intro y d v
    obtain ⟨i,rfl,_,h⟩ := H.old_of_large ((r.trans z').trans d) v
    have a := (monotone c u).le_iff_le.mp d
    rw [Scores.copy,Score.copy_old cu (w.trans a),Score.updated_above (Nat.le_of_lt_succ H.tier),
      g.roof a h]
  intro i y a b t v
  obtain ⟨j,rfl,_⟩ := H.old_of_large (r.trans a.le) (b.trans_lt (t.trans v))
  obtain ⟨l',rfl,_,s⟩ := H.old_of_large ((r.trans z').trans t.le) v
  have m := (monotone c u).le_iff_le.mp b
  have f := (monotone c u).lt_iff_lt.mp t
  exact Nat.eq_zero_of_not_pos fun e' => ((H.old_live (m.trans f.le)).mp e').ne'
    (g.sink ((monotone c u).lt_iff_lt.mp a) m f s)

theorem next : Chart δ (u+(u-c)+1) (D.copy c u k j) tight := by
  refine ⟨H.core,?_⟩
  intro z x a e
  rcases H.original e with ⟨h,p⟩|⟨i,y,b,rfl,rfl,rfl,p⟩
  · exact H.before_block p h
  rcases H.sides p with h|h
  · exact H.moved_block p h
  rw [old_of_lt (p.lt.trans h),old_of_lt h,old_of_lt (p.left.trans_lt (p.lt.trans h))]
  exact H.before_block p (h.trans H.lt)

#print axioms next
end Step

end Isle
end Twin
end GapStudy.GapNext.Leaf
