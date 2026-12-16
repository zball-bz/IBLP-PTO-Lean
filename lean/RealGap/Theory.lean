import RealGap.Head

/-! A first-order height theory in the same language and calculus as
the pinned thin and bare theories. The two added names below distinguish
the height theory alone from its extension asserting real recovery. -/
namespace GapStudy.RealGap
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
variable {U : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {a b c d f g i j k l q r t u x y z : U}

open Function Formula
variable {σ : ℕ → U} {ζ : ℕ → U → Prop} {D : (U → Prop) → Prop} {p : Formula}

def lc : Formula :=
  .all 0 (.imp (Index.ordinal 0) (.ex 1 (.ex 2 (Levels.history Truth.checks))))

def height : Formula :=
  .ex 3 (.and (tag 5 3)
    (.and (.all 4 (.imp (bel 4 3) (.ex 5 (Index.plus 3 4 5))))
      (.all 5 (.imp (Index.ordinal 5) (alt (bel 5 3)
        (.ex 4 (.and (bel 4 3) (Index.plus 3 4 5))))))))

def recover : Formula :=
  .all 2 (.imp (Reduct.subset 2) (tag 9 2))

def cutAx := (constructible Truth.checks).and (lc.and height)

/-- The height axioms plus the common named head. No real recovery is
assumed. Cartesian product is a theorem of this presentation. -/
def cut : Set Formula := {p | Base p ∨ p = cutAx}

/-- Named-head normalization of the weak height theory with recovery
included explicitly. No direction of conservativity is assumed here. -/
def tw : Set Formula := insert recover cut

theorem first_cut : cutAx.firstOrder := by
  simp [cutAx,lc,height,Formula.all,Formula.imp,firstOrder,tag,bel,alt,Index.ordinal_first,
    Index.plus_first,Levels.history_first,constructible_first]

theorem first_recover : recover.firstOrder := by
  simp [recover,Reduct.subset,Reduct.number,tag,firstOrder,Formula.all,Formula.imp]

theorem pure_cut (m : p ∈ cut) : p.firstOrder := by
  rcases m with b|rfl
  · exact b.first
  exact first_cut

theorem pure_tw (m : p ∈ tw) : p.firstOrder := by
  rcases m with rfl|b
  · exact first_recover
  exact pure_cut b

theorem valid_lc : lc.Real V D σ ζ ↔ LocalHist V := by
  simp (disch := decide) only [lc,real_all,real_imp,Index.ordinal_real,Real,
    Levels.history_real (Truth.checked _),update_self,update_of_ne,LocalHist,Levels.History.Runs]

theorem valid_height (H : HeadData V) : height.Real V D σ ζ ↔ Height H := by
  simp (disch := decide) only [height,real_all,real_imp,Index.ordinal_real,Index.plus_real,
    Real,real_alt,tag,bel,update_self,update_of_ne]
  constructor
  · rintro ⟨a,e,p⟩
    obtain rfl := (H.nameHeight _).mp e
    exact p
  exact fun h => ⟨_,(H.nameHeight _).mpr rfl,h⟩

theorem valid_recover (H : HeadData V) : recover.Real V D σ ζ ↔ OldReals H := by
  simp (disch := decide) only [recover,real_all,real_imp,Reduct.subset,Reduct.number,
    Real,tag,Mem,NatObj,RealObj,OldReals,update_self,update_of_ne,H.old]

theorem valid_cut (H : HeadData V) : Valid V (fun _ => True) cutAx ↔ Layers H := by
  have d (σ : ℕ → U) (ζ : ℕ → U → Prop) :
      cutAx.Real V (fun _ => True) σ ζ ↔ Layers H :=
    and_congr (constructible_real _) (and_congr valid_lc (valid_height H))
  exact ⟨fun v => (d _ _).mp (v (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial)),
    fun l σ ζ _ => (d σ ζ).mpr l⟩

theorem models_cut [Nonempty U] :
    (∀ p ∈ cut, Valid V (fun _ => True) p) ↔ ∃ M : Ground V, Layers M.toHeadData := by
  constructor
  · intro h
    obtain ⟨M⟩ := base_iff.mp (fun p e => h p (.inl e))
    exact ⟨M,(valid_cut M.toHeadData).mp (h _ (.inr rfl))⟩
  rintro ⟨M,l⟩ p (b|rfl)
  · exact base_iff.mpr ⟨M⟩ p b
  exact (valid_cut M.toHeadData).mpr l

theorem models_tw [Nonempty U] :
    (∀ p ∈ tw, Valid V (fun _ => True) p) ↔
      ∃ M : Ground V, Layers M.toHeadData ∧ OldReals M.toHeadData := by
  constructor
  · intro h
    obtain ⟨M,t⟩ := models_cut.mp (fun p e => h p (.inr e))
    exact ⟨M,t,(valid_recover M.toHeadData).mp
      (h _ (.inl rfl) (fun _ => M.omega) (fun _ _ => False) (fun _ => trivial))⟩
  rintro ⟨M,l,e⟩ p (rfl|b)
  · exact fun _ _ _ => (valid_recover M.toHeadData).mpr e
  exact models_cut.mpr ⟨M,l⟩ p b

theorem same_models [Nonempty U] :
    (∀ p ∈ cut, Valid V (fun _ => True) p) ↔ (∀ p ∈ segment 0, Valid V (fun _ => True) p) :=
  models_cut.trans segment_layers.symm

theorem sentences (p : Formula) :
    Derives (Readback.thin ∅) cut p ↔ Derives (Readback.thin ∅) (segment 0) p :=
  ⟨Bare.Reglue.transfer (fun _ e => pure_cut e) (fun _ e => segment_pure e)
    (fun m => same_models.mpr m),
   Bare.Reglue.transfer (fun _ e => segment_pure e) (fun _ e => pure_cut e)
    (fun m => same_models.mp m)⟩

theorem same_wo (Q : Declared.Order) : proves cut Q ↔ proves (loose 0) Q :=
  (sentences _).trans (exact_segment 0 Q)

theorem cut_pto : pto cut = pto (loose 0) := by
  have h : types cut = types (loose 0) :=
    Set.ext fun _ => exists_congr fun Q => and_congr (same_wo Q) Iff.rfl
  rw [pto,pto,h]

theorem lower_W (Q : Declared.Order) (h : proves (loose 0) Q) : proves tw Q :=
  Derives.mono ((same_wo _).mpr h) (Set.subset_insert _ _)

theorem lower_W_pto : pto (loose 0) ≤ pto tw := pto_le fun Q p => otp_le (lower_W Q p)

/-- The missing model theorem is precisely a single derivability goal.
Equivalence of *all* sentences is stronger than WO conservativity. -/
theorem recovery_iff :
    Derives (Readback.thin ∅) cut recover ↔
      ∀ {U : Type} {V : ℕ → U → U → Prop} (M : Ground V), Layers M.toHeadData →
        OnTail M.toHeadData := by
  constructor
  · intro d U V M h
    letI : Nonempty U := ⟨M.omega⟩
    have m := sound d (fun _ e => (Set.notMem_empty _ e).elim) (models_cut.mpr ⟨M,h⟩)
    exact (on_tail M h).mp ((valid_recover M.toHeadData).mp
      (m (fun _ => M.omega) (fun _ _ => False) (fun _ => trivial)))
  intro q
  apply OneY.PairPTO.ACA.Second.complete
  intro U _ V D non _ h
  obtain ⟨M,l⟩ := (models_cut (V:=V)).mp (fun p e => (Defined.pure_valid non (pure_cut e)).mp (h p e))
  exact fun _ _ _ => (valid_recover M.toHeadData).mpr ((on_tail M l).mpr (q M l))

theorem full_iff :
    (∀ p, Derives (Readback.thin ∅) tw p ↔ Derives (Readback.thin ∅) cut p) ↔
    Derives (Readback.thin ∅) cut recover := by
  refine ⟨fun h => (h _).mp (.hyp (.inl rfl)),?_⟩
  intro d p
  refine ⟨fun h => h.cut ?_,fun h => h.mono (Set.subset_insert _ _)⟩
  rintro _ (rfl|a)
  · exact d
  exact .hyp a

#print axioms models_tw
#print axioms same_models
#print axioms sentences
#print axioms same_wo
#print axioms cut_pto
#print axioms lower_W_pto
#print axioms recovery_iff
#print axioms full_iff
end GapStudy.RealGap
