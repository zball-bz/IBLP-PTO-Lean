import KPLevels.Return

/-! A single first-order sentence for the ranking principle.
The domain and order are arbitrary set parameters. The guards
are the named first uncountable of L and the shared omega. -/
namespace GapStudy.Separation
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OneY.PairPTO.ACA.Second Function BoundedDef
noncomputable section
variable {U X Y Z : Type} {V : ℕ → U → U → Prop}
    {Γ : Set (X → U)} {Δ : Set (Y → U)} {Θ : Set (Z → U)}
    {P Q : X → Prop} {f0 f1 f2 f3 f4 f5 f6 f7 f8 : X → U} {π : Y → X}
    {a b c d e f g h i j k l m n o p q r s t u v w x y z η : U}
open Formula
namespace Schema
variable {D : (U → Prop) → Prop} {σ : ℕ → U} {ζ : ℕ → U → Prop}

def lineAx : Formula :=
  .and (.all 6 (.imp (bel 6 0) (.neg (Graph.entry 1 6 6))))
  (.and (.all 6 (.all 7 (.all 8 (.imp (bel 6 0) (.imp (bel 7 0) (.imp (bel 8 0)
    (.imp (Graph.entry 1 6 7) (.imp (Graph.entry 1 7 8) (Graph.entry 1 6 8)))))))))
  (.all 6 (.all 7 (.imp (bel 6 0) (.imp (bel 7 0)
    (alt (Graph.entry 1 6 7) (alt (.eq 6 7) (Graph.entry 1 7 6))))))))

def rankAx : Formula := .and (Index.ordinal 4) (.and (surj 5 0 4)
  (.all 6 (.all 7 (.all 8 (.all 9 (.imp (Graph.entry 5 6 8) (.imp (Graph.entry 5 7 9)
    (.and (iffF (.eq 6 7) (.eq 8 9)) (iffF (Graph.entry 1 6 7) (bel 8 9))))))))))

def fallAx : Formula := .and (Graph.onDomain 5 3)
  (.and (.all 6 (.all 7 (.imp (Graph.entry 5 6 7) (bel 7 0))))
   (.all 6 (.all 7 (.all 8 (.all 9 (.imp (Check.succOf 6 7) (.imp (Graph.entry 5 6 8)
      (.imp (Graph.entry 5 7 9) (Graph.entry 1 9 8)))))))))

def rankAll : Formula := .imp (tag 5 2) (.imp (tag 7 3)
  (.all 0 (.all 1 (.imp (.all 6 (.imp (bel 6 0) (bel 6 2))) (.imp lineAx
    (alt (.ex 5 fallAx) (.ex 4 (.ex 5 rankAx))))))))

theorem line_real : lineAx.Real V D σ ζ ↔ Linear V (σ 0) (σ 1) := by
  simp (disch:=decide) only [lineAx,real_all,real_imp,Real,real_alt,bel,
    Graph.entry_real,update_self,update_of_ne]
  exact ⟨fun ⟨h,p,q⟩ => ⟨h,p,q⟩,fun v => ⟨v.irrefl,v.trans,v.total⟩⟩

theorem rank_real : rankAx.Real V D σ ζ ↔ Rank V (σ 0) (σ 1) (σ 4) (σ 5) := by
  simp (disch:=decide) only [rankAx,Rank,real_all,real_imp,Real,real_iffF,bel,Mem,
    Index.ordinal_real,surj_real,Graph.entry_real,update_self,update_of_ne]

theorem fall_real : fallAx.Real V D σ ζ ↔ Fall V (σ 3) (σ 0) (σ 1) (σ 5) := by
  simp (disch:=decide) only [fallAx,Fall,real_all,real_imp,Real,bel,Mem,
    Graph.onDomain_real,Check.succ_real,Graph.entry_real,update_self,update_of_ne]

theorem rankAll_real : rankAll.Real V D σ ζ ↔
    (V 5 (σ 2) (σ 2) → V 7 (σ 3) (σ 3) → Ranking V (σ 2) (σ 3)) := by
  simp (disch:=decide) only [rankAll,Ranking,Sub,real_all,real_imp,Real,real_alt,tag,bel,Mem,
    line_real,rank_real,fall_real,update_self,update_of_ne]

theorem rankAll_first : rankAll.firstOrder := by
  simp [rankAll,rankAx,fallAx,lineAx,firstOrder,Formula.all,Formula.imp,alt,iffF,tag,bel,
    Index.ordinal_first,surj_first,Check.succ_first,Graph.onDomain_first,Graph.entry_first]

theorem rankAll_valid (u : Head.Named V 5 a) (n : Head.Named V 7 w) :
    Valid V (fun _ => True) rankAll ↔ Ranking V a w := by
  constructor
  · intro h
    let σ := fun j : ℕ => if j=2 then a else w
    exact rankAll_real.mp (h σ (fun _ _ => False) (fun _ => trivial))
      ((u _).mpr rfl) ((n _).mpr rfl)
  intro h σ ζ _
  apply rankAll_real.mpr
  intro p q
  rw [(u _).mp p,(n _).mp q]
  exact h

#print axioms rankAll_valid
end Schema
end
end GapStudy.Separation
