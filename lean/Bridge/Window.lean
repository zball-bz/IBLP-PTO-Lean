import Carry.BareLast
import OneYTruth.Gap.RowRecRows

/-!
A positive height condition in exactly the bare set language.
Above any specified object require a set of strictly increasing limit
stages, addressed by the lexicographic letters ≤ a. No fixed upper
cutoff, numerical scheme, proof predicate or external order type
occurs in this axiom. L histories use the original Tarski checker.
-/
namespace GapStudy.Window
open OneY.PairPTO.ACA.Second Formula Function
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.GridFormula
variable {U : Type} {V : ℕ → U → U → Prop} {D : (U → Prop) → Prop}
    {σ : ℕ → U} {ζ : ℕ → U → Prop} {H : HeadData V} {d : ℕ}

def Slot (V : ℕ → U → U → Prop) (c g a x i : U) : Prop :=
  Mem V i c ∧ Mem V a i ∧ Endpoint.Limit V i ∧
  ∃ l v t, Levels.Row V g i l v t ∧ Mem V x l

def Table (V : ℕ → U → U → Prop) (d : ℕ) (c g a x f : U) : Prop :=
  (∀ w, Word V (List.replicate d a) w → ∃ i, Graph.Entry V f w i ∧
    (∀ j, Graph.Entry V f w j → j=i) ∧ Slot V c g a x i) ∧
  ∀ w v i j, Word V (List.replicate d a) w → Word V (List.replicate d a) v →
    Graph.Entry V f w i → Graph.Entry V f v j → Earlier V d w v → Mem V i j

def Supply (H : HeadData V) (d : ℕ) : Prop :=
  ∀ x, ∃ c g z f, Levels.History.Runs V c g z ∧
    (∃ v t, Levels.Row V g H.height H.carrier v t) ∧ Table V d c g H.height x f

/- Slots 0–6 are c, g, z, f, x, a and A respectively.
The original grid parser expects the bound in slot 1. -/
def letter (d j : ℕ) : Formula :=
  .ex 1 (.and (.eq 1 5) (word (List.replicate d 1) j))

def slot : Formula :=
  .and (bel 8 0) (.and (bel 5 8)
    (.and (.all 11 (.imp (bel 11 8) (.ex 12 (.and (bel 11 12) (bel 12 8)))))
      (.ex 11 (.ex 12 (.ex 13 (.and (Levels.atRow 8 11 12 13) (bel 4 11)))))))

def totalAx (d : ℕ) : Formula :=
  .all 7 (.imp (letter d 7) (.ex 8 (.and (Graph.entry 3 7 8)
    (.and (.all 10 (.imp (Graph.entry 3 7 10) (.eq 10 8))) slot))))

def orderAx (d : ℕ) : Formula :=
  .all 7 (.all 9 (.all 8 (.all 10
    (.imp (letter d 7) (.imp (letter d 9) (.imp (Graph.entry 3 7 8)
      (.imp (Graph.entry 3 9 10) (.imp (earlier d 7 9) (bel 8 10)))))))))

def ax (d : ℕ) : Formula :=
  .all 4 (.ex 5 (.ex 6 (.and (tag 5 5) (.and (tag 3 6)
    (.ex 0 (.ex 1 (.ex 2 (.ex 3 (.and (Levels.history Truth.checks)
      (.and (.ex 11 (.ex 12 (Levels.atRow 5 6 11 12))) (.and (totalAx d) (orderAx d))))))))))))

theorem word_first (bs : List ℕ) (n : ℕ) : (word bs n).firstOrder := by
  induction bs generalizing n with
  | nil => simp [word,Formula.all,firstOrder,bel]
  | cons _ _ ih => simp [word,Graph.pair_first,firstOrder,bel,alt,ih]

theorem earlier_first (d i j : ℕ) : (earlier d i j).firstOrder := by
  induction d generalizing i j with
  | zero => simp [earlier,firstOrder]
  | succ d ih => simp [earlier,firstOrder,Graph.pair_first,alt,bel,ih]

theorem first (d : ℕ) : (ax d).firstOrder := by
  simp [ax,tag,totalAx,orderAx,letter,slot,firstOrder,Formula.all,Formula.imp,bel,
    Levels.history_first,Levels.atRow_first,word_first,earlier_first,Graph.entry_first]

theorem letter_real {j : ℕ} (ne : j ≠ 1) :
    (letter d j).Real V D σ ζ ↔ Word V (List.replicate d (σ 5)) (σ j) := by
  have bd : ∀ b ∈ List.replicate d 1, b ≤ 1 :=
    fun _ h => le_of_eq (List.eq_of_mem_replicate h)
  simp (disch := decide) only [letter,Real,word_real _ bd,List.map_replicate,
    update_self,update_of_ne ne,update_of_ne (show 5≠(1:ℕ) by decide),exists_eq_left]

theorem slot_real :
    slot.Real V D σ ζ ↔ Slot V (σ 0) (σ 1) (σ 5) (σ 4) (σ 8) := by
  simp (disch := decide) only [slot,Slot,Endpoint.Limit,Real,real_all,real_imp,
    Levels.atRow_real,bel,Mem,update_self,update_of_ne]

theorem table_real :
    (Formula.and (totalAx d) (orderAx d)).Real V D σ ζ ↔
    Table V d (σ 0) (σ 1) (σ 5) (σ 4) (σ 3) := by
  simp (disch := decide) only [totalAx,orderAx,Table,Real,real_all,real_imp,letter_real,
    earlier_real,Graph.entry_real,slot_real,bel,Mem,update_self,update_of_ne]

theorem ax_real (d : ℕ) :
    (ax d).Real V D σ ζ ↔ ∀ x, ∃ a A, V 5 a a ∧ V 3 A A ∧
      ∃ c g z f, Levels.History.Runs V c g z ∧
        (∃ v t, Levels.Row V g a A v t) ∧ Table V d c g a x f := by
  have e {σ : ℕ → U} : ((totalAx d).Real V D σ ζ ∧ (orderAx d).Real V D σ ζ) ↔
      Table V d (σ 0) (σ 1) (σ 5) (σ 4) (σ 3) := table_real
  simp (disch := decide) only [ax,Real,real_all,Levels.history_real (Truth.checked V),
    Levels.History.Runs,Levels.atRow_real,tag,e,update_self,update_of_ne]

theorem valid (H : HeadData V) (d : ℕ) : Valid V (fun _ => True) (ax d) ↔ Supply H d := by
  constructor
  · intro r x
    obtain ⟨a,A,m,n,u⟩ := (ax_real d).mp
      (r (fun _ => H.omega) (fun _ _ => False) (fun _ => trivial)) x
    rw [(H.nameHeight _).mp m,(H.nameA _).mp n] at u
    exact u
  exact fun h _ _ _ => (ax_real d).mpr fun x =>
    ⟨_,_,(H.nameHeight _).mpr rfl,(H.nameA _).mpr rfl,h x⟩

#print axioms first
#print axioms valid
end GapStudy.Window
