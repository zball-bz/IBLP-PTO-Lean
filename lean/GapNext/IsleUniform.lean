import GapNext.IsleWaves

/-! Taking the least available reading gives a single clock over all widths. This lets the next distance level refer to the previous one. -/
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

noncomputable section
def offers (n : ℕ) (D : Scores) : Set O :=
  {a | ∃ M : Broad.Clock, M.domain n D ∧ M.tick n D=a}
def best (n : ℕ) (D : Scores) := sInf (offers n D)

theorem le {M : Broad.Clock} (h : M.domain n D) : best n D ≤ M.tick n D :=
  csInf_le (s:=offers n D) ⟨0,fun _ _ => bot_le⟩ ⟨M,h,rfl⟩

theorem attains {M : Broad.Clock} (h : M.domain n D) :
    ∃ N : Broad.Clock, N.domain n D ∧ N.tick n D=best n D :=
  csInf_mem (s:=offers n D) ⟨_,M,h,rfl⟩

theorem join {α : O} (b : ∀ {n D}, Soft δ n D →
    ∃ M : Broad.Clock, M.domain n D ∧ M.limit≤α) :
    ∃ G : Broad.Clock, G.limit=α ∧ Covers δ G := by
  have pick {n D} (g : Soft δ n D) : ∃ M : Broad.Clock, M.domain n D ∧ M.tick n D=best n D := by
    obtain ⟨_,h,_⟩ := b g
    exact attains h
  have read {n D E} (g : Soft δ n D) (q : Agree n D E) : best n E≤best n D := by
    obtain ⟨M,h,t⟩ := pick g
    exact (le (M.transfer h q).1).trans_eq ((M.transfer h q).2.trans t)
  refine ⟨⟨Soft δ,best,α,?_,fun h _ l => h.trim l,?_,?_,?_⟩,rfl,fun h => h⟩
  · intro n D e
    obtain ⟨M,h,L⟩ := b e
    exact (le h).trans_lt ((M.bounded h).trans_le L)
  · intro n D h m l
    obtain ⟨M,r,e⟩ := pick h
    exact (le (M.trim r l.le)).trans_lt ((M.drops r l).trans_eq e)
  · intro n D E h l
    exact ⟨h.read l,le_antisymm (read h l) (read (h.read l) l.symm)⟩
  intro u D c k j h f m
  let z : Step δ D u c k j false := ⟨⟨f,h.d⟩,h,m⟩
  obtain ⟨M,t,e⟩ := pick h
  have v := M.prepare t f m
  exact ⟨z.next,(le v.1).trans (v.2.trans_eq e)⟩

theorem grow (B : Center β) {M : Broad.Clock} (A : Covers δ M) (h : M.limit<depth β) :
    ∃ P : Broad.Clock, P.limit=depth β ∧ Covers (δ+1) P := by
  obtain ⟨P,t,w⟩ := Isle.begin A B h
  apply join
  intro n D d
  obtain ⟨Q,q,_,r⟩ := levels B t w (n+1)
  exact ⟨_,r (Nat.lt_succ_self _) d,q.le⟩

theorem zero (B : Center β) : ∃ P : Broad.Clock, P.limit=depth β ∧ Covers 0 P := by
  let G := allWidths B
  let M : Broad.Clock := ⟨G.domain,G.tick,G.limit,G.bounded,G.trim,G.drops,G.transfer,
    fun d f _ => G.prepare d f⟩
  refine ⟨M,rfl,?_⟩
  intro n D d
  change Shape n D
  refine ⟨d.d,?_⟩
  intro z s x l v w p t
  by_contra! g
  have q := d.rule ⟨s,l,v,w,t,g⟩
  have := q.endAt
  omega

#print axioms grow
end
end Isle
end Twin
end GapStudy.GapNext.Leaf
