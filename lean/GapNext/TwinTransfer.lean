import GapNext.TwinPaid

/-! Endpoints and their prices depend only on entries in the visible triangle. The minimum endpoint gives a numerical rank valid across changes of representation. -/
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

variable {G : Book}
noncomputable section

namespace Account
variable {θ : O} (B : Account G n D θ)

def transfer (g : Agree n D E) : Account G n E θ where
  fit := (G.transfer B.fit g).1
  tag := B.tag
  up := by
    intro x i j v l m
    rw [←g (by decide) le_rfl v] at m
    exact B.up v l m
  cap := by
    intro x v
    rw [←g (by decide) le_rfl v]
    exact B.cap v
  carry := by
    intro x y i l v m
    rw [←g (by decide) l v] at m
    exact B.carry l v m
  same := by
    intro x y i l v m h
    rw [←g (by decide) l v] at m
    rw [←g (by decide) le_rfl (l.trans_lt v)] at h
    exact B.same l v m h
  room := by
    intro a x t h p
    have e := h.score
    rw [←g (by decide) h.le h.valid,←g (by decide) le_rfl (h.le.trans_lt h.valid)] at e
    rw [←g (by decide) le_rfl (h.le.trans_lt h.valid)]
    exact (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone
      (G.readMass B.fit g a t))).trans (B.room ⟨h.le,h.valid,e⟩ (p.read h.valid g.symm))
end Account

def Plan.transfer (A : Plan G n D β τ) (g : Agree n D E) : Plan G n E β τ where
  b := A.b.transfer g
  role := A.role
  above := A.above
  below := A.below
  inc := A.inc
  low p q v t := A.low p q v (t.trans_eq (g (by decide) p.le q).symm)
  high e := A.high (Agree.star g.symm e)

namespace Book

def prices (G : Book) (β : Point (s+1)) (n : ℕ) (D : Scores) : Set O :=
  {α | ∃ τ, Nonempty (Plan G n D β τ) ∧ depth τ=α}

def value (G : Book) (β : Point (s+1)) (n : ℕ) (D : Scores) : O := sInf (G.prices β n D)

theorem minimal (h : Nonempty (Plan G n D β τ)) :
    ∃ γ, Nonempty (Plan G n D β γ) ∧ depth γ=G.value β n D :=
  csInf_mem (s:=G.prices β n D) ⟨depth τ,τ,h,rfl⟩

theorem estimate (A : Plan G n D β τ) : G.value β n D≤depth τ :=
  csInf_le (s:=G.prices β n D) ⟨0,fun _ _ => bot_le⟩ ⟨τ,⟨A⟩,rfl⟩

theorem strict (h : Nonempty (Plan G n D β τ)) (l : m<n) :
    G.value β m D<G.value β n D := by
  obtain ⟨_,⟨A⟩,e⟩ := minimal h
  exact (estimate (A.drop l)).trans_lt ((Dynamic.depth_lt (A.below l)).trans_eq e)

theorem agree_le (h : Nonempty (Plan G n D β τ)) (g : Agree n D E) :
    G.value β n E≤G.value β n D := by
  obtain ⟨_,⟨A⟩,e⟩ := minimal h
  exact (estimate (A.transfer g)).trans_eq e

theorem paid (h : Nonempty (Plan G (u+1) D β τ)) (H : Billing G D u c k j) :
    G.value β (u+(u-c)+1) (D.copy c u k j)≤G.value β (u+1) D := by
  obtain ⟨_,⟨A⟩,e⟩ := minimal h
  obtain ⟨r⟩ := A.reflect H
  exact (estimate (A.update H r)).trans_eq e

def extend (G : Book) (β τ : Point (s+1))
    (all : ∀ {D u c k j}, G.fits (u+1) D → Move D u c k j → G.permit D u c k j)
    (ready : ∀ {n D}, G.fits n D → Nonempty (Plan G n D β τ)) : Gauge where
  domain := G.fits
  tick := G.value β
  limit := depth τ + 1
  bounded h := by
    obtain ⟨A⟩ := ready h
    exact (estimate A).trans_lt (lt_add_of_pos_right _ one_pos)
  trim h _ q := (G.cut h q).1
  drops h _ l := strict (ready h) l
  transfer h g := ⟨(G.transfer h g).1,le_antisymm (agree_le (ready h) g)
    (agree_le (ready ((G.transfer h g).1)) g.symm)⟩
  prepare h f := by
    let p : Move _ _ _ _ _ := ⟨f,G.core h⟩
    let m : Billing G _ _ _ _ _ := ⟨p,all h p⟩
    exact ⟨m.done h,paid (ready h) m⟩

#print axioms extend
end Book
end
end Twin
end GapStudy.GapNext.Leaf
