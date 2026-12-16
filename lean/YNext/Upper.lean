import YNext.Certificates
import YCompare.Comparison

/-! Upper bound by actual single-layer rounds. A physical row and
its pivot determine the prescribed preparation without changing
the old endpoint first. The full comparison starts at width 2N+1
for a diagram with N physical lines. -/
namespace YNext
open IBLP IBLP.Shift
variable {X Y Z : Diagram} {r s : Line} {i j k l p m n t b c d x y z u v : ℕ}

open OneY.PairPTO (Score Scores)
variable {F G : Score} {side : Bool}
namespace Cut
local notation "C" => active X
local notation "P" => Line.pivot (active X)
local notation "L" => Line.minPt (active X)
local notation "N" => X.length
local notation "K" => dim (active X)
local notation "W" => IBLP.copy X
local notation "σ" => shiftPt X
variable (a : Cut X)
include a

open WF030
open OneY.PairPTO (roundRank seedRank)

omit a in
theorem change_view (D : Scores) (b : ℕ) :
    view (D.copy (b+P) (b+N) 0 K) b = update X (view D b) := by
  funext x y
  simp only [view,Scores.copy,update,Score.copy,Score.seam,
    Score.cap,Score.updated_above le_rfl,Nat.add_lt_add_iff_left,Nat.add_sub_add_left]
  by_cases z : y<N
  · rw [if_pos z,if_pos z]
  rw [if_neg z,if_neg z,Nat.add_sub_assoc (by omega : N-P≤y)]
  by_cases f : x<P
  · rw [if_pos f,if_pos f]
  rw [if_neg f,if_neg f]
  by_cases h : x<N
  · rw [if_pos h,if_pos h]
  rw [if_neg h,if_neg h,Nat.add_sub_assoc (by omega : N-P≤x)]

theorem prepared (D E : Scores) (b : ℕ) (m : ℕ) {f : ℕ → ℕ}
    (v : Cover X (view E b)) (u : Scores.Prepare 1 n D (b+N+1) E f) :
    ∃ G g, Scores.Prepare 1 n D (b+(copies X m).length+1) G g ∧
      Cover (copies X m) (view G b) := by
  induction m with
  | zero => exact ⟨_,_,u,v⟩
  | succ m ih =>
    obtain ⟨G,g,k,h⟩ := ih
    have l := a.iter m
    let T := copies X m
    let p := (active T).pivot
    have e : p<T.length := l.room
    have d : dim (active T)<view G b p T.length := l.rank_cut h
    have step := k.step (show b+p<b+T.length by omega) (Nat.lt_succ_self _)
      (show 0<1 by decide) (show dim (active T)+1≤G 0 (b+p) (b+T.length) from d)
    have v' := l.cover h
    rw [←change_view] at v'
    rw [copies,l.length,show b+((copies X m).length+((copies X m).length-
      (active (copies X m)).pivot))+1=b+T.length+1+(b+T.length-(b+p)) by
      change b+(T.length+(T.length-p))+1=_
      omega]
    exact ⟨_,_,step,v'⟩
end Cut

open WF030
open OneY.PairPTO (roundRank seedRank roundRank_lt round_accessible)

theorem payment {F : Scores} (a : Audit X) (p : Path IBLP.D X) (h : X≠[])
    (v : Cover X (view F b)) (m : ℕ) :
    ∃ G, Scores.Round 1 (b+X.length+1) F (b+(fs X m).length+1) G ∧
      Cover (fs X m) (view G b) ∧ Audit (fs X m) := by
  have l : 0<X.length := List.length_pos_iff.mpr h
  by_cases z : (active X).pivot=0
  · rw [fs,if_pos z]
    exact ⟨F,⟨_,_,_,.refl,by rw [List.length_dropLast];omega,rfl⟩,
      v.trim (List.dropLast_prefix _),a.trim (List.dropLast_prefix _)⟩
  have d := a.start (sound030.ofPath p) (Nat.pos_of_ne_zero z)
  obtain ⟨G,g,t,u⟩ := d.prepared F F b m v .refl
  have q := (d.iter m).room
  rw [d.exact_fs p]
  exact ⟨G,⟨_,_,_,t,by rw [List.length_dropLast];omega,rfl⟩,
    u.trim (List.dropLast_prefix _),(d.iter m).toAudit.trim (List.dropLast_prefix _)⟩

theorem controlled (y : ℕ × Scores) (r : Acc (OneY.PairPTO.R 1) y) (a : Audit X)
    (p : Path IBLP.D X) (v : Cover X (view y.2 b)) (w : y.1=b+X.length+1) :
    R X ≤ r.rank := by
  induction r generalizing X with
  | intro y s ih =>
    apply le_of_forall_lt
    intro α h
    obtain ⟨z,m,u⟩ := YCompare.cover_step (sound030.ofPath p) h
    obtain ⟨G,g,e,f⟩ := payment a p z v m
    let x := (b+(fs X m).length+1,G)
    have q : OneY.PairPTO.R 1 x y := by
      change Scores.Round 1 y.1 y.2 _ _
      rw [w];exact g
    have j := ih x q f (p.trans (fs_path (sound030.ofPath p) m)) e rfl
    exact (u.trans j).trans_lt ((show Acc (OneY.PairPTO.R 1) y from
      .intro _ s).rank_lt_of_rel q)

theorem finite_upper (a : Audit X) (p : Path IBLP.D X) :
    R X ≤ roundRank (s:=1) (by decide) (X.length+X.length+1) :=
  controlled _ (round_accessible (s:=1) (by decide) _) a p (Cover.initial X (audit_rows a)) rfl

theorem strict_upper (p : Path four X) (ne : X≠four) : R X < seedRank 2 :=
  (finite_upper (Stair.proper p ne) (Stair.four_path.trans p)).trans_lt (roundRank_lt _ _)

theorem upper : R four ≤ seedRank 2 := by
  have v := sound030.ofPath Stair.four_path
  rw [expand_lim v (by decide)]
  apply ciSup_le
  intro m
  exact (strict_upper (Path.single four _ (v.always _)) (fun h =>
    (step_lt v (Y:=op four (m+2)) ⟨by decide,_,rfl⟩).ne (congrArg R h))).le

#print axioms payment
#print axioms finite_upper
#print axioms strict_upper
#print axioms upper
end YNext
