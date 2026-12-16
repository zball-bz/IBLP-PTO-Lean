import YNext.Skipped
import IBLPShift.Fixed

/-! Arbitrarily large omitted intervals. The join at base one is
a genuine, computable operation on diagrams in the old library.
Here we transport entire paths, including zero-pivot steps. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}

open scoped Ordinal
variable {Z : Diagram}

theorem below_path_of_le (u : Path D X) (v : Path D Y) (l : Shift.R X≤Shift.R Y) :
    Path Y X := by
  rcases sound030.tri u v with d|e|d
  · exact ((sound030.ofPath v).down d).1
  · rw [e];exact .here _
  exact ((des_lt (sound030.ofPath u) d).not_ge l).elim

namespace Lift
variable (p : Link)

theorem step (u : Path D X) (q : Path D (p.join X)) (n : ℕ) :
    Path (p.join X) (p.join (op X n)) := by
  have h := sound030.ofPath u
  have w := sound030.ofPath q
  by_cases z : (active X).pivot=0
  · rw [op,if_pos (Or.inr z)]
    by_cases e : X=[]
    · subst X;exact .here _
    rw [←p.drop e,←IBLP.zero]
    exact .single _ _ (w.always _)
  rw [←p.op_eq h (clean u).kinds (Nat.pos_of_ne_zero z)]
  exact .single _ _ (w.always _)

theorem transport (u : Path D X) (q : Path D (p.join X)) (l : Path X Y) :
    Path (p.join X) (p.join Y) := by
  induction l with
  | here => exact .here _
  | next a n _ ih => exact ih.trans (step p (u.trans a) (q.trans ih) n)

theorem base (u : Path D p.first) (q : Path D (Shift.extra p.first p.base)) (l : p.base≤1) :
    Path (Shift.extra p.first p.base) (p.join p.first) := by
  have h := sound030.ofPath q
  have k := p.full_extra l h (clean u) 0
  have e : p.rep 1=p.first := (p.rep_next 0).trans p.join_empty
  rw [p.rep_next 1,e] at k
  rw [←k]
  exact .single _ _ (h.always _)

theorem whole (u : Path D p.first) (q : Path D (Shift.extra p.first p.base)) (l : p.base=1)
    (v : Path D X) (b : Shift.R X≤Shift.R p.first) :
    Path (Shift.extra p.first p.base) (p.join X) ∧
    Shift.R (p.join X)=Shift.R p.first*ω^(Shift.R X) := by
  have a := base p u q l.le
  have k := a.trans (transport p u (q.trans a) (below_path_of_le v u b))
  exact ⟨k,p.lift_rank l (clean u) (sound030.ofPath v) (clean v) (sound030.ofPath (q.trans k))⟩

end Lift

theorem manyX (d : ℕ) : Many (Bands.X d) := by
  cases d with
  | zero => rw [Bands.X0,←F0];exact F_many _
  | succ d =>
    rw [←Tower.numbered (Nat.succ_pos d)]
    exact wide_step (sound030.ofPath Path.belowB) (clean Path.belowB)
      (by rw [←F1];exact F_many _) (by decide) d

theorem pivotX (d : ℕ) : 1<(active (Bands.X d)).pivot := by
  cases d with
  | zero => decide
  | succ d =>
    rw [(Bands.blue d).pivot,Bands.b]
    have b : 0<Bands.a d := List.length_pos_iff.mpr (band_ne d)
    omega

theorem stage_pos (d h : ℕ) : 0<(stageAt d h).length := by
  have u := (sound030.ofPath (Bands.std d)).nested (show 0≤d+2*h+6 by omega)
  rw [IBLP.zero] at u
  apply lt_of_lt_of_le _ u.length_le
  have v := (Bands.anchor d).length_le
  change 4≤_ at v
  rw [List.length_dropLast];omega

theorem extra_ok (d h : ℕ) : Path D (extraAt d h) :=
  (Bands.std d).next _ ((sound030.ofPath (Bands.std d)).always _)

theorem after_path (d h : ℕ) : Path (extraAt d (h+1)) (after (stageAt d h)) := by
  have q : Many (extraAt d (h+1)) := wide_step (sound030.ofPath (Bands.std d))
    (clean (Bands.std d)) (manyX d) (pivotX d) (d+2*(h+1)+3)
  have u := sound030.ofPath (Bands.std d)
  have v : stageAt d h <+: extraAt d (h+1) := u.nested (by omega)
  apply next_inside (extra_ok d _) q v (stage_pos _ _)
  exact v.length_le.lt_of_ne (fun e => (intervening d h).ne (congrArg Shift.R (v.eq_of_length e)))

def link (d h : ℕ) : Link := ⟨stageAt d h,1,stage_pos d h,(sound030.ofPath (stage_valid d h)).rows⟩

def tuck (d h : ℕ) (X : Diagram) := (link d h).join X

theorem tuck_valid (u : Path D X) (l : Shift.R X≤Shift.R (stageAt d h)) :
    Path (extraAt d (h+1)) (tuck d h X) ∧
    Shift.R (tuck d h X)=Shift.R (stageAt d h)*ω^(Shift.R X) := by
  have a := after_path d h
  have b := Lift.whole (link d h) (stage_valid _ _) ((extra_ok _ _).trans a) rfl u l
  exact ⟨a.trans b.1,b.2⟩

#print axioms tuck_valid
end YNext.Book
