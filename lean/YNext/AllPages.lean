import YNext.PowerPage

/-! The second gluing. The seeds exhaust the actual 1-Y expressions
and their images exhaust the strict segment below the 02 root cofinally. -/
namespace YNext.Book
open IBLP IBLP.WF030 IBLP.Shift OneY OneY.PairPTO OneY.PairPTO.Native
open OneY.Numeric (GeneratedExpr GeneratedLt)
open YCompare (child)
open YNext.Tower (Full native stop)
variable {s t w : GeneratedExpr} {i j m n d h : ℕ} {X Y : Diagram}


theorem band_pre (d h : ℕ) : Bands.X d <+: fence (d+1) h := by
  have a : Bands.X d <+: (Bands.X (d+1)).dropLast := by
    rw [Bands.step,List.dropLast_concat];exact List.prefix_append _ _
  have u := sound030.ofPath (Bands.std (d+1))
  rw [←IBLP.zero] at a
  exact a.trans (u.nested (Nat.zero_le _))

theorem band_bound (d h : ℕ) : Shift.R (Bands.X d)≤Shift.R (fence (d+1) h) :=
  path_le ((sound030.ofPath (Bands.std (d+1))).next _) (Path.ofPrefix (band_pre d h))

theorem band_strict (d : ℕ) : Shift.R (Bands.X d)<Shift.R (Bands.X (d+1)) :=
  (band_bound d 0).trans_lt
    ((fence_strict (d+1) 0).trans ((power_target (d+1) _).mp ⟨0,le_rfl⟩))


theorem Crown.above_mid (c : Crown) {β : Ordinal.{0}} (b : β<Shift.R c.diagram)
    (u : rho s≤rho c.word)
    (r : ∀ m h, β<Shift.R ((c.run m).write s h)) :
    β<Shift.R (c.put s u) := by
  rcases u.eq_or_lt with e|e
  · have a := rho_inj e;subst s;rw [c.put_top];exact b
  rw [c.put_old ((c.source_iff _).mpr e)]
  exact r _ _

theorem above_band (e : seedRank (d+2)<rho s) (v : rho s≤seedRank (d+1+2)) :
    Shift.R (Bands.X d)<Shift.R ((seedPage (d+1)).put s v) := by
  refine Crown.above_mid _ (band_strict d) _ ?_
  intro m h
  obtain ⟨Q,r,k⟩ := (initial (d+1) m).written s h
  exact ((band_bound d m).trans_lt (crosses r (nonempty e))).trans_eq (congrArg Shift.R k)
def all : Lane where
  run d := (seedPage d).page
  grow := by
    intro i j h
    exact seedRank_strict (show i+2<j+2 by omega)
  cut d s b e := by
    rw [Crown.end_page]
    exact above_band e b

theorem cap_all (d : ℕ) : all.cap d=Bands.X d := Crown.end_page _

theorem unbounded (s : GeneratedExpr) : all.source s := by
  obtain ⟨n,l⟩ := (alpha_cofinal 2 _).mp (rho_lt_alpha s)
  exact ⟨n,l.le⟩

theorem full_target (X : Diagram) : all.target X ↔ Shift.R X<Shift.R IBLP.B := by
  constructor
  · rintro ⟨n,e⟩
    rw [cap_all] at e
    exact e.trans_lt (Tower.strict_block n)
  intro l
  obtain ⟨_,n,v⟩ := YCompare.cover_step (sound030.ofPath Path.belowB) l
  rw [fs,if_neg (by decide : (active IBLP.B).pivot≠0)] at v
  exact ⟨n,by rw [cap_all];exact v⟩

def forward (s : GeneratedExpr) := all.write s (unbounded s)
def reverse (X : Diagram) (u : Path D X) (v : Shift.R X<Shift.R IBLP.B) :=
  all.read X u ((full_target _).mpr v)

theorem forward_valid (s : GeneratedExpr) : Path D (forward s) := all.valid _ _

theorem forward_lt (s : GeneratedExpr) : Shift.R (forward s)<Shift.R IBLP.B :=
  (full_target _).mp ⟨_,all.high _⟩

theorem forward_strict (l : rho s<rho t) : Shift.R (forward s)<Shift.R (forward t) :=
  all.strict _ _ l

theorem forward_seed (d : ℕ) : forward (seedWord (d+2))=Bands.X d :=
  (all.at_cap d _).trans (cap_all d)

theorem reverse_adj (u : Path D X) (v : Shift.R X<Shift.R IBLP.B) :
    rho (reverse X u v)≤rho s ↔ Shift.R X≤Shift.R (forward s) :=
  all.adj _ _ _

theorem forward_cost (s : GeneratedExpr) : rho s≤Shift.R (forward s) := by
  induction s using generatedOrder.wf.induction with
  | h s ih =>
    apply le_of_forall_lt
    intro a l
    obtain ⟨t,rfl,g⟩ := below_rho l
    exact (ih t (lex_lt.mp l)).trans_lt (forward_strict l)

#print axioms forward
#print axioms reverse
#print axioms forward_seed
#print axioms reverse_adj
end YNext.Book
