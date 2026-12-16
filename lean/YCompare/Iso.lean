import YCompare.Decode

/-! The two explicit scans are inverse on the *whole* strict initial
segments. The source domain and target domain use their original
generated-order definitions. The inverse function uses only ordinary
finite list operations, even though surjectivity is proved by ranks. -/
namespace YCompare.Flat
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO.Native Ordinal
open OneY.Numeric (GeneratedExpr GeneratedLt ExpansionPath)
open OneY.PairPTO (rho below_rho rho_lt_iff)

abbrev Source := {s : GeneratedExpr // GeneratedLt s root}
abbrev Target := Beneath pair
def sourceLT (x y : Source) := GeneratedLt x.val y.val

theorem source_ok (s : Source) :
    UnitHeight s.val.val ∧ Path IBLP.D (draw s.val.val) := by
  have d := (rho_lt_iff _ _).mp ((typein_lt_typein _).mpr s.property)
  rcases (Numeric.path_of_strictDescent d).eq_or_first_step with e|⟨w,j,q⟩
  · exact ((show rho s.val < rho root from (typein_lt_typein _).mpr s.property).ne
      (congrArg rho (Subtype.ext e))).elim
  obtain ⟨_,n,rfl⟩ := Numeric.step_iff_nonempty.mp j
  have t : Path IBLP.D (draw (branch n).val) := by
    rw [(align n).2]
    exact pair_path.next _ ((sound030.ofPath pair_path).always _)
  have k := stable t (branch_flat n) q
  exact ⟨k.1,t.trans k.2⟩

theorem source_rank (x : Source) : rho x.val = R (draw x.val.val) :=
  rank (source_ok x).1 (sound030.ofPath (source_ok x).2)

theorem lt_iff {X Y : Diagram} (p : Path IBLP.D X) (q : Path IBLP.D Y) :
    R X < R Y ↔ keys X < keys Y := by
  refine ⟨fun l => (sound030.order p q).mp ?_,
    fun h => des_lt (sound030.ofPath q) ((sound030.order p q).mpr h)⟩
  rcases sound030.tri p q with a|rfl|b
  · exact a
  · exact (lt_irrefl _ l).elim
  exact (l.not_gt (des_lt (sound030.ofPath p) b)).elim

theorem same {X Y : Diagram} (p : Path IBLP.D X) (q : Path IBLP.D Y) (h : R X=R Y) :
    X=Y := by
  rcases sound030.tri p q with a|a|b
  · exact ((des_lt (sound030.ofPath q) a).ne h).elim
  · exact a
  exact ((des_lt (sound030.ofPath p) b).ne h.symm).elim

def encode (s : Source) : Target :=
  ⟨draw s.val.val,(fromD (source_ok s).2).1,(lt_iff (source_ok s).2 pair_path).mp
    ((source_rank s).symm.trans_lt (((typein_lt_typein _).mpr s.property).trans_eq root_rank))⟩

theorem onto (x : Target) : ∃ s : Source, encode s = x := by
  have p := below_path pair_path x
  have t : R x.val < rho root := ((lt_iff p pair_path).mpr x.property.2).trans_eq root_rank.symm
  obtain ⟨w,e,a⟩ := below_rho t
  let s : Source := ⟨w,(typein_lt_typein _).mp ((rho_lt_iff _ _).mpr a)⟩
  exact ⟨s,Subtype.ext (same (source_ok s).2 p ((source_rank s).symm.trans e))⟩

theorem inverse_exists (x : Target) : ∃ t : Source, t.val.val.values = decode x.val := by
  obtain ⟨s,rfl⟩ := onto x
  exact ⟨s,(decode_draw (source_ok s).1).symm⟩

theorem decoded_legal (x : Target) : ZeroY.Legal (decode x.val) := by
  obtain ⟨s,e⟩ := inverse_exists x
  rw [←e]
  exact s.val.val.legal

def input (x : Target) : ZeroY.Expr := ⟨decode x.val,decoded_legal x⟩
theorem input_generated (x : Target) : Numeric.Generated (input x) := by
  obtain ⟨s,e⟩ := inverse_exists x
  rw [← (show s.val.val = input x from ZeroY.Expr.ext e)]
  exact s.val.property

def inverse (x : Target) : Source :=
  ⟨⟨input x,input_generated x⟩,by
    obtain ⟨s,e⟩ := inverse_exists x
    rw [← (show s.val = (⟨input x,input_generated x⟩ : GeneratedExpr) from
      Subtype.ext (ZeroY.Expr.ext e))]
    exact s.property⟩

theorem left_inv (s : Source) : inverse (encode s)=s :=
  Subtype.ext (Subtype.ext (ZeroY.Expr.ext (decode_draw (source_ok s).1)))
theorem right_inv (x : Target) : encode (inverse x)=x := by
  obtain ⟨s,rfl⟩ := onto x
  rw [left_inv]

/-- Both computational directions are explicit. -/
def equiv : sourceLT ≃r priorTo pair where
  toEquiv := ⟨encode,inverse,left_inv,right_inv⟩
  map_rel_iff' := by
    intro a b
    change keys (draw a.val.val)<keys (draw b.val.val) ↔ GeneratedLt a.val b.val
    rw [←lt_iff (source_ok a).2 (source_ok b).2,←source_rank,←source_rank]
    exact typein_lt_typein _

theorem compatibility (s : Source) (n : ℕ) :
    decode (fs (encode s).val n) = (Numeric.expand s.val.val n).values ∧
    draw (Numeric.expand s.val.val n)=fs (encode s).val n := by
  obtain ⟨a,b⟩ := transfer _ (source_ok s).1 n
  exact ⟨by change decode (fs (draw s.val.val) n)=_;rw [←b,decode_draw a],b⟩

theorem inverse_step (x : Target) (n : ℕ) :
    decode (fs x.val n) = (Numeric.expand (input x) n).values := by
  have p := (compatibility (inverse x) n).1
  rw [right_inv] at p
  exact p

#print axioms source_rank
#print axioms onto
#print axioms left_inv
#print axioms right_inv
#print axioms equiv
#print axioms compatibility
#print axioms inverse_step
end YCompare.Flat
