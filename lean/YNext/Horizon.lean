import YNext.LocalOrder

/-! Precisely which physical ranks are covered by a single turn.
For a limit step the supremum is the physical control prefix itself.
This also gives a terminating test for an arbitrary target, even outside
the image of the translation. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


variable {P Q G H : Panel} {p : Tower.Deal}

theorem raw_lt (u : Path D X) (v : Path D Y) :
    Shift.R X<Shift.R Y ↔ keys X<keys Y := by
  rw [←sound030.order u v]
  refine ⟨?_,des_lt (sound030.ofPath v)⟩
  intro l
  rcases sound030.tri u v with d|e|d
  · exact d
  · exact (l.ne (congrArg Shift.R e)).elim
  exact ((des_lt (sound030.ofPath u) d).not_ge l.le).elim

def lessTest (u : Path D X) (v : Path D Y) : Decidable (Shift.R X<Shift.R Y) :=
  if e : keys X<keys Y then .isTrue ((raw_lt u v).mpr e)
  else .isFalse (fun h => e ((raw_lt u v).mp h))

def coversTest (u : Path D X) (v : Path D Y) : Decidable (Shift.R X≤Shift.R Y) :=
  match lessTest v u with
  | .isTrue h => .isFalse h.not_ge
  | .isFalse h => .isTrue (le_of_not_gt h)

theorem common {Z : Diagram} (a : X <+: Z) (b : Y <+: Z) (l : X.length≤Y.length) :
    X <+: Y := by
  convert List.prefix_take_iff.mpr (show X <+: Z ∧ X.length≤Y.length from ⟨a,l⟩) using 1
  rw [←List.prefix_iff_eq_take.mp b]

namespace Panel
theorem valid_out (P : Panel) : Path D P.out := P.valid.trans (Path.ofPrefix P.pre)

theorem length (P : Panel) : size P.term ≤ P.out.length := by
  have z : ∀ j, j<size P.term → j<P.finish j := by
    intro j
    induction j with
    | zero => exact P.pos
    | succ j ih =>
      intro u
      exact (Nat.succ_le_of_lt (ih (by omega))).trans_lt (P.rise (Nat.lt_succ_self _) u)
  rcases Nat.eq_zero_or_pos (size P.term) with h|h
  · omega
  have u := (z (size P.term-1) (by omega)).trans_le (P.limit (by omega))
  omega

theorem fixed (P : Panel) (ne : P.term.val.values≠[]) (e : P.Paid=none) (n : ℕ) :
    ((P.next ne).run n).out=((P.next ne).run 0).out := by
  let p := P.next ne
  have h := p.ordered (Nat.zero_le n)
  have l : size (p.run n).term=size (p.run 0).term := by
    rw [p.term,p.term,P.empty_size e,P.empty_size e]
  change (p.run n).out=(p.run 0).out
  rw [out,out,l]
  split
  · rfl
  exact (h.saved _ (by omega)).symm

end Panel

namespace Panels.Start
variable (a : Panels.Start p P X)
include a

theorem tendsto (m : ℕ) : ∃ n, expand X m <+: (a.showAt n).out := by
  let n := max m (expand X m).length
  have h := (a.data.stage 0)
  have pre : expand X m <+: expand X n := h.ready.more h.ctrl (le_max_left _ _)
  refine ⟨n,common pre (a.showAt n).pre ?_⟩
  apply le_trans _ (a.showAt n).length
  change _≤size (child P.term n)
  rw [a.len]
  exact (le_max_right _ _).trans ((strictMono_nat_of_lt_succ p.progress).id_le n)

theorem sup {α : Ordinal.{0}} :
    (∃ n, α≤Shift.R (a.showAt n).out) ↔ α<Shift.R X := by
  have u := sound030.ofPath a.data.valid
  have z : X≠[] := List.ne_nil_of_length_pos (a.data.stage 0).ne
  constructor
  · rintro ⟨n,l⟩
    have b := YCompare.fs_lt u z n
    rw [fs,if_neg a.data.positive.ne'] at b
    exact (l.trans (path_le (sound030.ofPath (a.showAt n).valid)
      (Path.ofPrefix (a.showAt n).pre))).trans_lt b
  intro h
  obtain ⟨_,m,v⟩ := YCompare.cover_step u h
  rw [fs,if_neg a.data.positive.ne'] at v
  obtain ⟨n,q⟩ := a.tendsto m
  exact ⟨n,v.trans (path_le (a.showAt n).sound (Path.ofPrefix q))⟩

end Panels.Start
#print axioms Panels.Start.sup
end YNext.Book
