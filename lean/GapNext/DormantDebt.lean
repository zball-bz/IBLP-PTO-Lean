import GapNext.DormantNear

/-! A width-one low copy consumes the outstanding debt and leaves only isolated children. -/
namespace GapStudy.GapNext.Leaf
open OneY.PairPTO OneY.PairPTO.Window.Relax
open Price (old old_of_lt old_of_ge old_cut old_lt old_strict)
open Ordinal
open scoped Ordinal
variable {m n x y z a b c u k j p q r t i v l : ℕ} {D E : Scores}


namespace Dormant
open OneY OneY.Numeric Native
open GapStudy.GapNext.Dynamic (Point Edge depth)
variable {s h : ℕ} {β τ : Point (s+1)} {v t : ZeroY.Expr}

theorem barrier_child (sh : Shallow 2 t) (rd : Reads 2 t D) (p : D.Valid 2 t.values.length)
    (g : Barrier h t.values.length D) (l : h<t.values.length) (w : Step v t) :
    Barrier h v.values.length (scores (word v)) := by
  let u := t.values.length-1
  have e : t.values.length = u+1 := by unfold u;omega
  rw [e] at p g
  obtain ⟨k,j,E,a,r,_⟩ := native sh rd e w
  have v₁ : ∀ {m F}, Events k j u D m F → h≤m ∧ F.Valid 2 (m+1) ∧ Barrier h (m+1) F := by
    intro m F s
    induction s with
    | stop => exact ⟨by omega,p,g⟩
    | step _ f ih => exact ⟨ih.1.trans (Nat.le_add_right _ _), f.valid ih.2.1,
        Barrier.next ih.2.2 (Barrier.left ih.2.2 ih.1 ih.2.1 f) f.lt _ _⟩
  intro x y m z t
  rw [←r (by decide : 0<2) (by omega) t]
  exact (v₁ a).2.2 m z (by omega)

namespace Near
variable (Q : Near u x y D)
include Q

theorem finish (sh : Shallow 2 t) (rd : Reads 2 t D) (l : t.values.length=u+1)
    (debt : 0<D 0 y u) (N : ℕ) :
    Diagram (expand t N).values.length (active x (scores (word (expand t N)))) := by
  let E := scores (word (expand t N))
  let m := (expand t N).values.length
  let f := Q.paid sh rd l debt
  let b : BadAt (word t) 0 0 u y := (findBadRoot_sound _ _ _ f).2
  have g := Q.bud
  have p := Q.endAt
  have d := g.atOne
  have w := scores_valid (word (expand t N)) 2 m
  have loc {a} (e : x<a) : a = y+Blocks.offset y u (a-y) := by
    rw [Blocks.offset,show u-y=1 by omega,Nat.mul_one]
    omega
  have no {i a c} (e : x<a) (z : a<c) (s : c<m) : E i a c=0 := by
    unfold E
    rw [paid_score l b f N s,loc (e.trans z)]
    have j := Blocks.early_bound b i (c-y) (p:=a) (by omega) (z.trans_eq (loc (e.trans z)))
    unfold Score.cap at j
    split_ifs at j <;> omega
  have hit {a z} (s : Star (active x E) m a z) : a=x ∧ 0<E 1 a z := by
    have v := s.hit
    unfold active mask at v
    split at v
    · omega
    next r =>
    have h : x≤a := le_of_not_gt fun q => r ⟨rfl,decide_eq_true q,s.lt.ne⟩
    exact ⟨h.eq_or_lt.resolve_right (fun e => v.ne' (no e s.lt s.last)) |>.symm,v⟩
  have first {i} (a : x<m) (r : i<2) : E i x x=D i x x := by
    unfold E
    rw [paid_score l b f N a,Blocks.first b i le_rfl (by omega),←rd r le_rfl (by omega)]
  refine ⟨mask_valid w _,?_,?_,?_⟩
  · intro a z s
    have r := hit s
    have lz := r.1.symm.trans_lt s.lt
    have pr (m : ℕ) :
        score (expandedMountain (word t) b 1) x (y+Blocks.offset y u m)=1 := by
      induction m with
      | zero =>
        rw [Blocks.offset,Nat.zero_mul,Nat.add_zero,Blocks.first b _ (by omega) (by omega),
          ←rd (by decide : 1<2) (by omega) (by omega),g.top]
      | succ m ih =>
        rw [←Blocks.prior b 1 m (by omega) le_rfl (by omega)]
        exact ih
    rw [r.1,active,mask,if_neg (fun g => (lt_irrefl x) (of_decide_eq_true g.2.1)),
      paid_score l b f N s.last,loc lz]
    exact pr _
  · intro a z s
    obtain ⟨rfl,_⟩ := hit s
    rw [active,low]
    change E 0 z z=E 0 a a+1
    rw [first (s.lt.trans s.last) (by decide),g.floor]
    unfold E
    rw [paid_score l b f N s.last,loc s.lt,
      Blocks.within b 0 (z-y) le_rfl le_rfl (by omega),Blocks.raised_above _ le_rfl,
      ←rd (by decide : 0<2) le_rfl (by omega),g.height]
  intro a z s i j v _ _ e t
  have r := hit s
  rw [active,low]
  exact no (r.1.symm.trans_lt v) e t

#print axioms barrier_child
#print axioms finish
end Near
end Dormant
end GapStudy.GapNext.Leaf

