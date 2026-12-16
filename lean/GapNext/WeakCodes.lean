import ZThree.Columns

/-! The exact real clock and tagged row conventions for countable-index recursion. -/
namespace GapStudy.GapNext.Weak
open GapStudy.ThreeSort GapStudy.ThreeSort.Arithmetic
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap Function
variable {M : ThreeSort.Model} {ρ : ThreeSort.Env M}

namespace Syntax

def ex (k : Kind) (p : Low) : Low := .neg (.all k (.neg p))
def alt (p q : Low) : Low := .neg (.and (.neg p) (.neg q))

theorem ex_eval (k : Kind) (p : Low) (ρ : ThreeSort.Env M) :
    (ex k p).eval ρ ↔ ∃ x, p.eval (ρ.bind k x) := by simp [ex,Low.eval]

theorem alt_eval (p q : Low) (ρ : ThreeSort.Env M) :
    (alt p q).eval ρ ↔ p.eval ρ ∨ q.eval ρ := by
  simp only [alt,Low.eval]
  tauto

def packed (i j z : ℕ) := Low.and (.rel Raw.fstIndex z i) (.rel Raw.sndIndex z j)
def tagged (z0 z1 i x z : ℕ) := Low.all .num ((Low.mem 0 z).iff
  (alt (packed (z0+1) (i+1) 0)
    (ex .num (.and (packed (z1+2) 0 1) (.mem 0 x)))))

def edge (e i j : ℕ) := ex .num (.and (packed (i+1) (j+1) 0) (.mem 0 e))
def taggedBit (z0 z1 i x F : ℕ) :=
  ex .real (.and (tagged z0 z1 i (x+1) 0) (.elem 0 F))

end Syntax

variable (B : Local.Ground M)

def Before (e : M.R) (i j : M.N) := M.lower (B.pack i j) e
noncomputable def address (i : M.N) (x : M.R) := B.pair (B.numeral i) x
def Bit (F : M.F) (i : M.N) (x : M.R) := M.upper (address B i x) F

theorem inject {i j : M.N} {x y : M.R} (e : address B i x = address B j y) : i=j ∧ x=y :=
  ⟨B.numeral_inj (B.pair_eq e).1,(B.pair_eq e).2⟩

theorem address_body (i : M.N) (x : M.R) (k : M.N) :
    M.lower k (address B i x) ↔ B.pack B.zero i = k ∨ ∃ j, B.pack B.one j = k ∧ M.lower j x := by
  rw [address,B.read]
  simp [Local.Ground.combine,B.numeral_mem]

namespace Syntax
theorem packed_eval (i j z : ℕ) (ρ : ThreeSort.Env M) :
    (packed i j z).eval ρ ↔ B.pack (ρ.n i) (ρ.n j) = ρ.n z := by
  simp only [packed,Low.eval,B.ar.raw.fst_graph,B.ar.raw.snd_graph]
  constructor
  · rintro ⟨a,b⟩
    rw [a,b]
    exact B.ar.raw.pair_unpair _
  intro h
  rw [←h]
  exact ⟨(B.ar.raw.left_pair _ _).symm,(B.ar.raw.right_pair _ _).symm⟩

theorem tagged_eval (a b i x z : ℕ) (ρ : ThreeSort.Env M)
    (u : ρ.n a=B.zero) (v : ρ.n b=B.one) :
    (tagged a b i x z).eval ρ ↔ address B (ρ.n i) (ρ.r x) = ρ.r z := by
  simp only [tagged,Low.eval,Low.iff_eval,alt_eval,ex_eval,packed_eval B,Env.bind,cons,u,v]
  exact ⟨fun h => M.real_ext fun k => (address_body B _ _ k).trans (h k).symm,
    fun e k => by rw [←e]; exact address_body B _ _ k⟩

theorem edge_eval (e i j : ℕ) (ρ : ThreeSort.Env M) :
    (edge e i j).eval ρ ↔ Before B (ρ.r e) (ρ.n i) (ρ.n j) := by
  simp only [edge,ex_eval,Low.eval,packed_eval B,Env.bind,cons]
  change (∃ z : M.N, B.pack (ρ.n i) (ρ.n j)=z ∧ M.lower z (ρ.r e)) ↔ _
  simp [Before]

theorem taggedBit_eval (a b i x F : ℕ) (ρ : ThreeSort.Env M)
    (u : ρ.n a=B.zero) (v : ρ.n b=B.one) :
    (taggedBit a b i x F).eval ρ ↔ Bit B (ρ.f F) (ρ.n i) (ρ.r x) := by
  rw [taggedBit,ex_eval]
  constructor
  · rintro ⟨z,p⟩
    obtain ⟨h,s⟩ := (show (tagged a b i (x+1) 0).eval (ρ.bind .real z) ∧
      M.upper z (ρ.f F) from p)
    have e : address B (ρ.n i) (ρ.r x) = z :=
      (tagged_eval B a b i (x+1) 0 (ρ.bind .real z) u v).mp h
    subst z
    exact s
  intro h
  let z := address B (ρ.n i) (ρ.r x)
  exact ⟨z,(tagged_eval B a b i (x+1) 0 (ρ.bind .real z) u v).mpr rfl,h⟩

end Syntax
#print axioms inject
#print axioms Syntax.tagged_eval
#print axioms Syntax.edge_eval
end GapStudy.GapNext.Weak

