import YNext.LowMove
import YNext.Clear

/-! An upper arrow can cross a growing lower band. Its old source and
old target need not have the same lower height. The two offset maps
commute up to, through, and beyond the widened subinterval. -/
namespace YNext.Band
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock
open OneY OneY.RootGeometry OneY.PairPTO.Native

variable {X Y : Diagram} {k : Block} {P R : Profile}
variable {F G J : ℕ→ℕ→ℕ} {w : ℕ→ℕ}
variable {b i j l m n q t u v x y z : ℕ}

namespace Plan
variable {p : Plan}

namespace BlockStep
variable (s : BlockStep p X F R G b)
local notation "K" => Block.mk X b
local notation "W" => expand X (b+1)
local notation "V" => expand X b
local notation "N" => p.edge b
local notation "L" => p.edge (b+1)
local notation "E" => p.new (b+1)
local notation "T" => p.stretch (b+1)
local notation "S" => stitch p R X b F G
include s


theorem projected (v : p.src≤j) (lt : i<j) (u : j≤p.last)
    (e : p.old.high t j=some i) (q : H (p.L.height j+1)+t≤p.stop j) :
    Aligned K (F j ∘ skip (p.L.height i+1) (p.L.height j+1))
      (S (E j) ∘ skip (p.L.height i+p.inc (b+1) i+1) (p.L.height j+p.inc (b+1) j+1))
      p.seam (2*p.inc (b+1) i) (H (p.L.height i+1)+t) := by
  have h := p.paired e (b+1)
  have l : skip (p.L.height i+1) (p.L.height j+1) (H (p.L.height i+1)+t)≤p.stop j := by
    rw [skip_top h.lt.le];exact q
  rw [Nat.add_right_comm (p.L.height i) _ 1,Nat.add_right_comm (p.L.height j) _ 1]
  intro x a y c
  obtain ⟨w,z⟩ := h.space c
  rw [Function.comp_apply,w,Function.comp_apply]
  have m : skip (p.L.height i+1) (p.L.height j+1) x ≤ p.stop j := (lift_le a).trans l
  rcases v.eq_or_lt with rfl|r
  · rw [p.inc_early lt,Nat.mul_zero,more_nil] at c
    rw [show y=0 by omega,Nat.add_zero,Nat.add_zero]
    exact s.mark m
  exact s.aligned r.le (by omega) _ m _ z

theorem upper_new (v : p.src≤j) (u : j≤p.last) (a : t<p.cap)
    (cut : j=p.src → p.upper=true → p.slot≤t)
    (endAt : j=p.last → p.upper=true ∧ t<p.slot)
    (old : p.old.high t j=some i) :
    Upper W R S (E i) (E j) t := by
  have y := p.high_ok a.le endAt
  have ij : i<j := (p.U.row t).parent_left old
  have lead := ij.trans_le u
  have early := (p.support old).2
  have mid : j=p.src → p.point p.floor≤H (p.L.height j+1)+t := by
    intro q;subst j
    cases g : p.upper with
    | true =>
      rw [point,if_pos g];exact Nat.add_le_add_left (cut rfl g) _
    | false =>
      rw [point,if_neg (by rw [g];decide)]
      have := (p.small_pay g).1
      change A p.slot≤H (p.floor+1)+t
      unfold A H B;omega
  obtain ⟨lo,hi⟩ := s.in_zone v u y mid
  have z : (F j ∘ skip (p.L.height i+1) (p.L.height j+1))
      (H (p.L.height i+1)+t)=F j (H (p.L.height j+1)+t) := by
    rw [Function.comp_apply,skip_top (Nat.succ_le_succ early.le)]
  rw [←z] at lo hi
  have sh : H (p.L.height i+1)+t+1≤p.stop i := by
    rw [stop,p.span_left lead]
    change _≤H (p.L.height i+1)+p.cap;omega
  have va : Vertical X (F i) (F j ∘ skip (p.L.height i+1) (p.L.height j+1))
      (H (p.L.height i+1)+t) := s.input.sheet.high (Nat.lt_succ_of_le u) a y old
  have h := va.grow s.stage lo hi ((s.column lead.le).slice sh)
    (s.projected v ij u old y) (Nat.zero_le _)
  have w := p.raised (b+1) i t
  unfold stretch at w
  rw [Nat.add_zero,w] at h
  unfold Upper
  rw [s.rules.height lead.le (by omega),s.rules.height u (fun z => (endAt z).1)]
  exact h

theorem upper (l : y≤L) (a : t<p.cap) (q : H (R.height y+1)+t≤p.atStep R (b+1) y)
    (e : R.high t y=some x) : Upper W R S x y t := by
  rcases s.rules.high_split l q e with ⟨v,r⟩|⟨j,i,v,u,rfl,rfl,c,z,h⟩
  · exact s.upper_before v a r e
  exact s.upper_new v u a c z h

theorem window : Window p X F R S (b+1) := by
  refine ⟨⟨s.lines,fun u => s.clear (Nat.le_of_lt_succ u),
    fun u => s.lower (Nat.le_of_lt_succ u),fun u => s.upper (Nat.le_of_lt_succ u)⟩,
    fun _ h => s.fixed h,s.first,?_⟩
  intro i l
  rw [←p.last_at]
  exact s.mark l

end BlockStep

theorem windows (a : Input p X F) (r : Rules p R) (b : ℕ) :
    ∃ G, Window p X F R G b := by
  induction b with
  | zero => exact ⟨F,a.initial r⟩
  | succ b ih =>
    obtain ⟨G,w⟩ := ih
    exact ⟨_,(BlockStep.window (p:=p) ⟨a,r,w⟩)⟩

#print axioms BlockStep.upper
#print axioms windows
end Plan
end YNext.Band
