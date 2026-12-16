import Strong.Clock

namespace GapStudy.GapNext.Strong
open ThreeSort ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
open Weak (Before)
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}


namespace Syntax
open Weak.Syntax (clock ex alt ex_eval alt_eval packed packed_eval edge edge_eval clock_eval
  tagGuard tags skip)
variable (B : Local.Ground M)

def hits (J L c i y : ℕ) : Low :=
  .and (.mem y J) (.and (edge L y c) (edge 0 i y))

def complete (I J L : ℕ) : Low :=
  .all .num ((Low.mem 0 I).imp (ex .num (hits J L 2 1 0)))

def onto (I J L : ℕ) : Low :=
  .all .num ((Low.mem 0 J).imp ((edge L 0 1).imp
    (ex .num (.and (.mem 0 I) (edge 0 0 1)))))

def respects (I E J L : ℕ) : Low :=
  .all .num ((Low.mem 0 I).imp (.all .num ((hits J L 2 1 0).imp
    (.all .num ((Low.mem 0 I).imp (.all .num ((hits J L 4 1 0).imp
      (.and ((Low.eq 3 1).iff (.eq 2 0)) ((edge E 3 1).iff (edge L 2 0))))))))))

def cut (I E J L : ℕ) :=
  ex .num (.and (.mem 0 J) (ex .real
    (.and (complete (I+1) (J+1) (L+1)) (.and (onto (I+1) (J+1) (L+1))
      (respects (I+1) (E+1) (J+1) (L+1))))))

theorem cut_eval (I E J L : ℕ) (ρ : ThreeSort.Env M) :
    (cut I E J L).eval ρ ↔ Cut B (ρ.r I) (ρ.r E) (ρ.r J) (ρ.r L) := by
  simp only [cut,complete,onto,respects,hits,ex_eval,Low.eval,Low.imp_eval,Low.iff_eval,
    edge_eval B,Env.bind,cons]
  rfl

def pair (i j z : ℕ) : Low :=
  .all .num ((Low.mem 0 z).iff
    (alt (ex .num (.and (packed 2 0 1) (.mem 0 i)))
      (ex .num (.and (packed 3 0 1) (.mem 0 j)))))

def label (I E x z : ℕ) :=
  ex .real (.and (pair (E+1) (x+1) 0) (pair (I+1) 0 (z+1)))

theorem pair_eval (i j z : ℕ) (ρ : ThreeSort.Env M)
    (a : ρ.n 0=B.zero) (b : ρ.n 1=B.one) :
    (pair i j z).eval ρ ↔ B.pair (ρ.r i) (ρ.r j)=ρ.r z := by
  simp only [pair,Low.eval,Low.iff_eval,alt_eval,ex_eval,packed_eval B,Env.bind,cons,a,b]
  exact ⟨fun h => M.real_ext fun i => (B.read _ _ i).trans (h i).symm,
    fun e n => by rw [←e];exact B.read _ _ _⟩

theorem label_eval (I E x z : ℕ) (ρ : ThreeSort.Env M)
    (a : ρ.n 0=B.zero) (b : ρ.n 1=B.one) :
    (label I E x z).eval ρ ↔ address B (ρ.r I) (ρ.r E) (ρ.r x)=ρ.r z := by
  rw [label,ex_eval]
  refine Iff.trans (b:=∃ y, B.pair (ρ.r E) (ρ.r x)=y ∧ B.pair (ρ.r I) y=ρ.r z) (exists_congr fun y => ?_) ?_
  · exact and_congr (pair_eval B _ _ _ (ρ.bind .real y) a b)
      (pair_eval B _ _ _ (ρ.bind .real y) a b)
  exact ⟨fun ⟨_,e,h⟩ => by rw [address,e,h],fun h => ⟨_,rfl,h⟩⟩

#print axioms cut_eval
#print axioms label_eval
end Syntax

end GapStudy.GapNext.Strong
