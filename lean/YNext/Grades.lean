import YNext.Supply
import Carry.Spectrum

/-! Lexicographic tickets over the actual fair order. Both coordinates
and every finite band offset fit strictly below the same target seed. -/
namespace YNext.Priced
open OneY.PairPTO
variable {r H k i j l n m : ℕ}
variable {p q w : Fee r H} {x y z a b c : Name r H}
variable {f g : Name r H → Name r H} {S T : Finset (Name r H)}

open Ordinal
open scoped Ordinal
open OneY.PairPTO.Window.Relax.Meter (prod_lt add_lt)
noncomputable section

theorem omega_seed (r : ℕ) : ω < seedRank (r+2) := by
  have e : 1<seedRank (r+2) := by
    have u : (Name.first r 1).height<(Name.top r 1).height := Name.bottom
    have v : 0<(Name.top r 1).height := (show 0≤(Name.first r 1).height from bot_le).trans_lt u
    simpa using ((Order.succ_le_iff.mpr v).trans_lt (Name.rank _))
  have g := (isNormal_opow one_lt_omega0).strictMono e
  rwa [opow_one,seed_fixed (Nat.succ_pos r)] at g

theorem segment_step {α β γ δ ε : Ordinal.{0}} (a : β<δ) (u : γ<α) :
    α*β+γ<α*δ+ε := by
  have e := add_lt_add_right u (α*β)
  rw [←Ordinal.mul_succ] at e
  exact e.trans_le ((mul_le_mul_right (Order.succ_le_iff.mpr a) _).trans le_self_add)

namespace Fee

def height (p : Fee r H) := Window.orderType r H * p.band + p.root.height

theorem small (p : Fee r H) : p.height<Window.orderType r H*ω := by
  have h := segment_step (ε:=0) (natCast_lt_omega0 p.band)
    (show p.root.height<Window.orderType r H from typein_lt_type _ _)
  rwa [add_zero] at h

theorem ordered (e : p.Before q) : p.height<q.height := by
  rcases e with a|⟨a,b⟩
  · exact segment_step (Nat.cast_lt.mpr a) (typein_lt_type _ _)
  unfold height;rw [a]
  exact add_lt_add_right (show p.root.height<q.root.height from b) _

theorem total (p q : Fee r H) : p.Before q ∨ p=q ∨ q.Before p := by
  rcases lt_trichotomy p.band q.band with t|t|t
  · exact .inl (.inl t)
  · rcases lt_trichotomy p.root q.root with z|z|z
    · exact .inl (.inr ⟨t,z⟩)
    · right;left;cases p;cases q;congr
    exact .inr (.inr (.inr ⟨t.symm,z⟩))
  exact .inr (.inr (.inl t))

theorem lift_down (q : Fee r H) (h : f q.root≤q.root) : (q.map f).height≤q.height :=
  add_le_add_right (show (f q.root).height≤q.root.height from h) _

end Fee

structure Grade (r H : ℕ) where
  owner : Name r H
  fee : Fee r H

namespace Grade
variable {a b c : Grade r H}

def earlier (a b : Grade r H) := a.owner<b.owner ∨ a.owner=b.owner ∧ a.fee.Before b.fee

def height (a : Grade r H) :=
  (Window.orderType r H*ω)*a.owner.height + a.fee.height

def map (f : Name r H→Name r H) (a : Grade r H) : Grade r H :=
  ⟨f a.owner,a.fee.map f⟩

theorem bound (a : Grade r H) : a.height<seedRank (r+2) := by
  have h := prod_lt (Window.Relax.each r H) (omega_seed r)
  exact add_lt (prod_lt h a.owner.rank) (a.fee.small.trans h)

theorem ordered (h : a.earlier b) : a.height<b.height := by
  rcases h with t|⟨t,e⟩
  · exact segment_step t a.fee.small
  unfold height;rw [t];exact add_lt_add_right (Fee.ordered e) _

theorem total (a b : Grade r H) : a.earlier b ∨ a=b ∨ b.earlier a := by
  rcases lt_trichotomy a.owner b.owner with t|t|t
  · exact .inl (.inl t)
  · rcases Fee.total a.fee b.fee with z|z|z
    · exact .inl (.inr ⟨t,z⟩)
    · right;left;cases a;cases b;congr
    exact .inr (.inr (.inr ⟨t.symm,z⟩))
  exact .inr (.inr (.inl t))

theorem iff_height : a.earlier b ↔ a.height<b.height := by
  refine ⟨ordered,fun h => ?_⟩
  rcases total a b with e|rfl|e
  · exact e
  · exact (lt_irrefl _ h).elim
  exact ((ordered e).not_ge h.le).elim

theorem wf (r H : ℕ) : WellFounded (@earlier r H) := by
  have e : @earlier r H = InvImage (fun x y : Ordinal.{0} => x<y) height :=
    funext fun _ => funext fun _ => propext iff_height
  rw [e];exact InvImage.wf _ wellFounded_lt

theorem move_down (e : Compress S a.owner a.fee f) (x : a.owner∈S) (y : a.fee.root∈S) :
    (a.map f).height≤a.height :=
  add_le_add (mul_le_mul_right (show (f a.owner).height≤a.owner.height from e.down _ x) _) (Fee.lift_down _ (e.down _ y))

end Grade

#print axioms Grade.bound
#print axioms Grade.wf
end
end YNext.Priced
