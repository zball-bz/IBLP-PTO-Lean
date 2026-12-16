import YNext.Join

/-! Locate the first physical seed strictly above a given diagram,
then the first suitable physical cut of that seed. Both searches
terminate by cofinality and test only the raw finite keys. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


structure Spot (x : Below) where
  d : ℕ
  h : ℕ
  low : firstWidth d≤h
  upper : Shift.R x.val≤Shift.R (stageAt d h)
  earlyD : ∀ m, m<d → Shift.R (Bands.X m)≤Shift.R x.val
  earlyH : ∀ k, firstWidth d≤k → k<h → Shift.R (stageAt d k)<Shift.R x.val

theorem into_seed (x : Below) : ∃ d, Shift.R x.val<Shift.R (Bands.X d) := by
  obtain ⟨m,v⟩ := (full_target _).mpr (below x)
  rw [cap_all] at v
  exact ⟨m+1,v.trans_lt (band_strict m)⟩

theorem into_stage (l : Shift.R X<Shift.R (Bands.X d)) :
    ∃ n, Shift.R X≤Shift.R (stageAt d (firstWidth d+n)) := by
  obtain ⟨m,v⟩ := (power_target d _).mpr l
  rw [cap_power] at v
  have u := sound030.ofPath (Bands.std d)
  have g : stageAt d m <+: stageAt d (firstWidth d+m) := u.nested (by omega)
  exact ⟨m,(v.trans (stage_bound d m)).trans (path_le (u.next _) (Path.ofPrefix g))⟩

def locate (x : Below) : Spot x := by
  have p := below_path Path.belowB x
  letI : DecidablePred (fun m => Shift.R x.val<Shift.R (Bands.X m)) :=
    fun m => lessTest p (Bands.std m)
  let d := Nat.find (into_seed x)
  have a : Shift.R x.val<Shift.R (Bands.X d) := Nat.find_spec (into_seed x)
  letI : DecidablePred (fun k => Shift.R x.val≤Shift.R (stageAt d (firstWidth d+k))) :=
    fun k => coversTest p (stage_valid _ _)
  let i := Nat.find (into_stage a)
  refine ⟨d,firstWidth d+i,by omega,Nat.find_spec (into_stage a),
    fun _ l => le_of_not_gt (Nat.find_min (into_seed x) l),?_⟩
  intro k r l
  have u := lt_of_not_ge (Nat.find_min (into_stage a) (show k-firstWidth d< i by omega))
  rwa [Nat.add_sub_of_le r] at u

namespace Spot
variable {x y : Below} (p : Spot x) (q : Spot y)

def out := tuck p.d p.h x.val

theorem order : Shift.R x.val<Shift.R (Bands.X p.d) :=
  p.upper.trans_lt (stage_strict _ _)

theorem cert : Path (extraAt p.d (p.h+1)) p.out ∧
    Shift.R p.out=Shift.R (stageAt p.d p.h)*Ordinal.omega0^(Shift.R x.val) :=
  tuck_valid (below_path Path.belowB x) p.upper

theorem path : Path D p.out := (extra_ok _ _).trans p.cert.1

theorem rank : Shift.R p.out=Shift.R (stageAt p.d p.h)*Ordinal.omega0^(Shift.R x.val) :=
  p.cert.2

theorem left : Shift.R (stageAt p.d p.h)≤Shift.R p.out := by
  rw [p.rank]
  exact Ordinal.le_mul_left _ (Ordinal.opow_pos _ Ordinal.omega0_pos)

theorem right : Shift.R p.out≤Shift.R (extraAt p.d (p.h+1)) :=
  path_le (sound030.ofPath (extra_ok _ _)) p.cert.1

theorem high : Shift.R p.out<Shift.R (Bands.X p.d) :=
  p.right.trans_lt (step_lt (sound030.ofPath (Bands.std p.d))
    ⟨band_ne _,p.d+2*(p.h+1)+5,rfl⟩)

theorem increase : Shift.R x.val<Shift.R p.out := by
  rcases p.upper.eq_or_lt with e|e
  · have pos := rank_pos (sound030.ofPath (stage_valid p.d p.h))
      (List.ne_nil_of_length_pos (stage_pos _ _))
    rw [p.rank,e]
    have z := ((Ordinal.isNormal_mul_right pos).strictMono.comp
      (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono) pos
    simpa only [Function.comp_apply,Ordinal.opow_zero,mul_one] using z
  exact e.trans_le p.left

theorem higher (l : Shift.R x.val<Shift.R y.val) : Shift.R p.out<Shift.R q.out := by
  have le : p.d≤q.d := le_of_not_gt (fun h => (q.order.trans_le (p.earlyD _ h)).not_ge l.le)
  rcases le.eq_or_lt with a|a
  · have u : p.h≤q.h := le_of_not_gt (fun h => by
      have b := p.earlyH q.h (a.symm ▸ q.low) h
      rw [a] at b
      exact ((b.trans l).not_ge q.upper))
    rcases u.eq_or_lt with f|f
    · rw [p.rank,q.rank,a,f]
      have pos := rank_pos (sound030.ofPath (stage_valid q.d q.h))
        (List.ne_nil_of_length_pos (stage_pos _ _))
      exact (Ordinal.isNormal_mul_right pos).strictMono
        ((Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono l)
    have b : Shift.R p.out<Shift.R (stageAt q.d q.h) := by
      apply lt_of_le_of_lt p.right
      rw [a]
      have y := sound030.ofPath (Bands.std q.d)
      have k : extraAt q.d (p.h+1) <+: stageAt q.d q.h := y.nested (by omega)
      apply prefix_lt (y.next _) k
      rw [extraAt,show q.d+2*(p.h+1)+5=q.d+2*p.h+7 by omega]
      have v : op (Bands.X q.d) (q.d+2*p.h+8) <+: op (Bands.X q.d) (q.d+2*q.h+6) :=
        y.nested (by omega)
      apply lt_of_lt_of_le _ v.length_le
      rw [expand_op (pos_band q.d) (q.d+2*p.h+5),expand_op (pos_band q.d) (q.d+2*p.h+6)]
      exact grow_raw (Bands.std q.d) (pos_band q.d) _
    exact b.trans_le q.left
  exact (p.high.trans_le (q.earlyD _ a)).trans q.increase
end Spot
#print axioms locate
#print axioms Spot.higher
end YNext.Book
