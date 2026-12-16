import IBLPShift.Tower

/-! Finding the two-row limit immediately below the seventh unit step. -/
namespace IBLP.Shift
open WF030 OneY.PairPTO Ordinal
open OmegaY.PTO OmegaY.PTO.Gap.Original
variable {X : Diagram}

def beforePeak (X : Diagram) := X++[⟨1,[2,X.length+1],[]⟩]
def closedTop (X : Diagram) := after X ++ [⟨2,[0,1,X.length+1,X.length+2],[]⟩]

theorem before_actual (d : ℕ) :
    run op (F (d+1)) (List.replicate 7 1)=beforePeak (F d) := by
  have e : leaf d=⟨2,[2,3,4,(F d).length+1],[]⟩ := by
    rw [F_len,show 4+d+1=5+d by omega];rfl
  have h := sound030.ofPath (F_path (d+1))
  rw [F_succ,e] at h ⊢
  exact seven (leaf_prior d) h

theorem before_path (d : ℕ) : Path IBLP.D (beforePeak (F d)) := by
  rw [←before_actual];exact below_run (F_path _) _

theorem closed_prefix (pre : four <+: X) : closedTop X <+: op (beforePeak X) 2 := by
  let T := beforePeak X
  let n := X.length
  let g := Line.mk 1 [0,1,n+1] []
  let f := Line.mk 2 [0,1,n+1,n+2] []
  have a : active T=⟨1,[2,n+1],[]⟩ := by simp [T,n,beforePeak,active]
  have b : T.length=n+1 := by simp [T,beforePeak,n]
  have c : T.dropLast=X := List.dropLast_concat
  have u : (active T).pivot=2 := by rw [a];rfl
  have low : 4≤n := pre.length_le
  have ff : ∃ v, T.drop 1=⟨1,[0,1,2],[]⟩::⟨2,[0,1,2,3],[]⟩::⟨1,[2,3,4],[]⟩::v := by
    obtain ⟨v,ev⟩ : four <+: T := pre.trans (List.prefix_append _ _)
    rw [←ev];exact ⟨_,rfl⟩
  obtain ⟨v,ev⟩ := ff
  have e : (copy T).dropLast.drop (T.length-1) =
      g::f::((transfer T (active T) ⟨1,[2,3,4],[]⟩)::v.map (transfer T (active T))).dropLast := by
    rw [copy,u,show 2-1=1 by decide,ev,List.map_cons,List.map_cons,List.map_cons,
      List.dropLast_append_cons,List.dropLast_cons_cons,List.dropLast_cons_cons,
      ←List.length_dropLast,List.drop_left]
    have t : transfer T (active T) ⟨1,[0,1,2],[]⟩ = g := by
      rw [transfer,a,b]
      change Line.mk 1 [0,1,2+(n+1-2)] []=_
      rw [show 2+(n+1-2)=n+1 by omega]
    have q : transfer T (active T) ⟨2,[0,1,2,3],[]⟩ = f := by
      rw [transfer,a,b]
      change Line.mk 2 [0,1,2+(n+1-2),3+(n+1-2)] []=_
      rw [show 2+(n+1-2)=n+1 by omega,show 3+(n+1-2)=n+2 by omega]
    rw [t,q]
  have gap1 : gap X g=[] := rfl
  have gap2 : gap (X++[g]) f=[] := by
    apply noGap
    have h : line (X++[g]) (n+1)=g := lineApp X [g] rfl 0
    change (line (X++[g]) (n+1)).father≤1
    rw [h];exact Nat.le_refl _
  change closedTop X <+: op T 2
  rw [expand_op (by omega),expand,show copies T 1=copy T by rfl,e,c]
  rw [List.length_cons,List.length_cons,scan,show markCompletion X _ g=g by rfl,gap1]
  change closedTop X <+: scan (_+1) (X++[g]) _ (f::_)
  rw [scan,show markCompletion (X++[g]) _ f=f by rfl,gap2]
  exact scanPrior (X++[g]++[f]) _ _ _

theorem closed_hop (pre : four <+: X) (p : Sound (closedTop X)) :
    op (closedTop X) 1=peak X := by
  have h : four <+: after X := pre.trans (List.prefix_append _ _)
  refine first_rule h p (r:=⟨1,[X.length+1,X.length+2],[]⟩)
    (by exact Nat.zero_lt_succ _) (by change 1≤4;decide) ?_ ⟨[],rfl⟩
  rw [show (after X).length=X.length+1 by simp [after]]
  change Line.mk 1 [X.length+1,1+(X.length+1+1-1)] []=_
  rw [show 1+(X.length+1+1-1)=X.length+2 by omega]

theorem peak_path (d : ℕ) : Path IBLP.D (peak (F d)) := by
  have h := before_path d
  have e := (h.next 2 ((sound030.ofPath h).always _)).trans (Path.ofPrefix (closed_prefix (leaf_prior d)))
  rw [←closed_hop (leaf_prior d) (sound030.ofPath e)]
  exact e.next _ ((sound030.ofPath e).always _)

theorem peak_seed (d : ℕ) : R (peak (F d))=nextLimit (R (F d)) :=
  peak_type (peak_path d) (List.length_pos_iff.mpr (F_ne d))

def code02 := run op (ones 11) [2,0,0,1]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 6000000 in
theorem code02_eq : code02=peak IBLP.B := by cbv

theorem peak_02 : R code02=nextLimit (R IBLP.B) := by
  rw [code02_eq];exact peak_seed 1

theorem peak_02_if (calibration : R IBLP.B=type OneY.Numeric.GeneratedLt) :
    R (ones 12) < R code02 ∧ R code02 ≤ G 1 (by decide) := by
  rw [at02_rank,peak_02,calibration,← rank_calibration.2]
  exact ⟨(epsilon_interval 1 (by decide)).1,(epsilon_interval 1 (by decide)).2.1⟩

#print axioms peak_seed
#print axioms peak_02
#print axioms peak_02_if
end IBLP.Shift
