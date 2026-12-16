import Station.Extend
import YNext.Quiet

/-! The portion of the source segment lying at and above a cut.
Earlier completed segments lie below the first moved point, except
possibly for their terminal joint. -/
namespace GapStudy.Station
open IBLP IBLP.Shift IBLP.WF030 IBLP.Shift.AtBlock YNext
variable {m s t c i j n u v w x y : ℕ} {B E : Book} {k : Block} {f F : Fn}

structure Surface (m : ℕ) (B : Book) (u c s n : ℕ) (k : Block) : Prop where
  block : AtBlock k
  path : Trail m B k.X u n
  cut : k.P=(B u).atN (cell m c s)
  level : s≤m+1
  covered : cell m c s≤n
  spare : (B u).atN n < k.X.length
  earlier : ∀ v, v<u → ∀ t, t<(B v).stop → (B v).atN t<k.A
  positive : 0<c ∨ u=0 ∧ s=m+1

namespace Surface
variable (d : Surface m B u c s n k)
include d

theorem slot (h : x≤n) : (B u).atN x<k.X.length := (d.path.track.le h le_rfl).trans_lt d.spare

theorem high (h : cell m c s≤x) (l : x≤n) : k.P≤(B u).atN x :=
  d.cut.trans_le (d.path.track.le h l)

theorem actual (p : 0<x) (h : x≤n) : (B u).row x=k.row ((B u).atN x) :=
  d.path.final.path.row _ p h

theorem quiet (h : v<u) (l : x<(B v).stop) : k.φ ((B v).atN x)=(B v).atN x :=
  d.block.old _ (d.earlier _ h _ l)

theorem zero (h : v<u) (l : x<(B v).stop) : YNext.width k ((B v).atN x)=0 :=
  Exact.fixed_width d.block (d.earlier _ h _ l)

theorem direct_pivot (p : Direct m B t v j u i f) (l : cell m i t ≤ n) :
    (k.row ((B u).atN (cell m i t))).pivot=(B v).atN (cell m j t) := by
  rw [←d.actual (Nat.lt_trans (by decide) (cell_pos ..)) l]
  exact p.signal.cut

theorem normal (l : cell m c s ≤ cell m i t) (a : t≤m) (b : cell m i t ≤ n) :
    Normal m B u i t := by
  apply d.path.final.profile.ordinary _ _ a b
  by_cases y : i=0
  · subst i
    rcases d.positive with p|⟨_,rfl⟩
    · exact ((slot_lt p (a.trans (Nat.le_succ _))).not_ge ((wall_lt m c s).le.trans l)).elim
    unfold cell at l
    have z := wall_mono (m:=m) (Nat.zero_le c)
    omega
  exact .inr (Nat.pos_of_ne_zero y)

theorem rates (lo : cell m c s ≤ x) (hi : x≤n)
    (q : ((B u).row x).count ≤ 2 ∨
      ((B u).row x).pivot<k.A ∨ YNext.width k ((B u).row x).pivot=0) :
    YNext.width k ((B u).atN x)=0 := by
  apply Exact.rate d.block (d.high lo hi) (d.slot hi)
  rwa [←d.actual ((((show 0<2 by decide).trans (cell_pos ..))).trans_le lo) hi]

theorem ordinary (low : ∀ i t, t≤m → cell m i t<cell m c s →
      YNext.width k ((B u).atN (cell m i t))=0) (q : t≤m) (p : cell m i t ≤ n) :
    YNext.width k ((B u).atN (cell m i t))=0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases lt_or_ge (cell m i t) (cell m c s) with e|e
    · exact low _ _ q e
    obtain ⟨w,j,f,r⟩ := d.normal e q p
    apply d.rates e p
    right;right
    rw [r.signal.cut]
    rcases r.wire.levels.eq_or_lt with rfl|l
    · have b := r.wire.progress rfl
      exact ih j b ((cell_mono b.le le_rfl).trans p)
    exact d.zero l ((cell_mono le_rfl r.wire.grade).trans_lt (r.wire.limit l))

theorem last (a : cell m c s ≤ peak m i) (p : peak m i ≤ n) :
    YNext.width k ((B u).atN (peak m i))=0 := by
  apply d.rates a p
  rcases d.path.final.profile.last _ p with q|⟨v,j,f,h,_⟩
  · exact .inl q.1
  have t := h.wire.terminal rfl
  exact .inr (.inl (h.signal.cut.trans_lt (d.earlier _ t _ (h.wire.limit t))))

theorem next_wall (l : cell m c s ≤ wall m (i+1)) (p : wall m (i+1) ≤ n) :
    YNext.width k ((B u).atN (wall m (i+1)))=0 := by
  apply d.rates l p
  have e : peak m i≤n := by rw [wall_peak] at p;omega
  rcases d.path.final.profile.last _ e with q|⟨v,j,f,h,_,a⟩
  · exact .inl (q.2 p)
  have t := h.wire.terminal rfl
  exact .inr (.inl ((a p).2.trans_lt (d.earlier _ t _ ((h.wire.vert t).2.2 rfl))))

theorem rate (low : ∀ i t, t≤m → cell m i t<cell m c s →
      YNext.width k ((B u).atN (cell m i t))=0) (a : cell m c s ≤ x) (b : x ≤ n) :
    YNext.width k ((B u).atN x)=0 := by
  have h := cell_pos m c s
  obtain ⟨i,t,l,rfl⟩ := covers (m:=m) (by omega : 2≤x)
  cases t with
  | zero =>
    cases i
    · rw [wall_zero] at a
      omega
    exact d.next_wall a b
  | succ t =>
    rw [show wall m i+t.succ=cell m i t by unfold cell;omega] at *
    rw [width] at l
    by_cases y : t=m+1
    · subst t;exact d.last a b
    exact d.ordinary low (by omega) b

#print axioms rate
end Surface
end GapStudy.Station
