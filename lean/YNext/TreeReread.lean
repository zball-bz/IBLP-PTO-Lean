import YNext.TreeCarry
import YNext.TicketRowAddress

namespace YNext.TreeBook
open OmegaY
open OmegaY.PTO (Stem stem_bump bump_degree bump_coeff_same)
open scoped Classical
noncomputable section
variable {F G : Frame} {x y z : Fin F.width} {a b c α β : Row} {d j i K L : ℕ}

open Row (bump)
variable {K : ℕ}

theorem Tail.path (n : F.Normal) (h : Tail F x.val a d)
    (e : F.arrow a x.val y.val) (v : bump a d<F.limit) : Path F (bump a d) x y :=
  ⟨n,⟨a,d,h.leaf,rfl⟩,v,fun _ s t => n.lower e s (h.maximal s t)⟩

theorem Path.demand (h : Path F (bump a d) x y) (v : Occurs F x a) : F.arrow a x.val y.val :=
  h.each _ v (Row.lt_bump _ _)

namespace Carry
variable (p : Carry F G K)

def atCol (x : Fin F.width) : Fin G.width := ⟨p.col x.val,p.below x.isLt⟩

theorem transfer (f : Strict F K) (g : Strict G K) (t : LastRow F d x a)
    (h : Path F (bump a d) x y) :
    Path G (bump (p.row x.val a) d) (p.atCol x) (p.atCol y) :=
  (p.keep x.isLt (f.protect t.tail)).toTail.path g.full (p.direct (h.demand t.occurs))
    (p.space _ _ _ h.low)

def change (f : Strict F K) (g : Strict G K) : Readdress F G K F.width where
  source := f.full
  target := g.full
  col := p.atCol
  row x := p.row x.val
  mono {x y} t _ := p.strict (a:=x.val) (b:=y.val) t
  occurs {x a} _ h := p.leaf x.isLt h
  band _ _ := p.high _ _ _ le_rfl
  stem {x a} _ h _ t := (p.high _ _ _ t.le).trans (f.height x.isLt h t)
  last {x a d} _ h := Tail.last (x:=p.atCol x) (p.keep x.isLt (f.protect h.tail)).toTail
  path {x y a b d} _ h t e r := by
    have l := r.demand h.occurs
    have ly := (f.shape l).2.2.2
    have v : a≤b := t.2 _ ly ((Row.lt_bump _ _).trans_eq e.symm)
    exact ⟨p.agree (f.protect h.tail) l v e,p.transfer f g h r⟩
end Carry

#print axioms Carry.change
end
end YNext.TreeBook
