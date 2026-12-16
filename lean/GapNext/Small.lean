import GapNext.Clock

/-! Bounded formulas with parameters, internal history fields, and
bounded assignments. These lemmas are independent of the particular
length of any clock or valuation. -/
namespace GapStudy.GapNext
open OneY.PairPTO.ACA OneY.PairPTO.ACA.Second OneY.PairPTO.Calibration
open OmegaY.PTO.Gap OmegaY.PTO.Gap.Reduct OmegaY.PTO.Gap.Thin
open OmegaY.PTO.Gap.Thin.Bare OmegaY.PTO.Gap.Thin.Bare.Reglue
open OmegaY.PTO.Gap.Thin.PacketTower OmegaY.PTO.Gap.Thin.Canonical
open BoundedDef Function Levels.History GapStudy.RealGap
variable {U X Y : Type} {V : ℕ → U → U → Prop} {H : HeadData V}
    {Γ : Set (X → U)} {Δ : Set (Y → U)}
    {a b c d e f g h i j k l m n p q r s t u v w x y z : U}
    {A B C D E F G J K L P R S T W : U}


variable {i' j' k' a' b' c' x' f' g' v' w' u' z' : X → U}
open Formula

theorem some_in {P : X → U → Prop} (t : Term Γ x')
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ r : Y → U, Term Δ r → Def V Δ (fun y => P (π y) (r y))) :
    Def V Γ (fun x => ∃ r, Mem V r (x' x) ∧ P x r) :=
  exists_mem t (h Prod.fst (BoundedDef.Map.fst Γ id) Prod.snd (Term.snd _ _))

theorem all_in {P : X → U → Prop} (t : Term Γ x')
    (h : ∀ {Y : Type} {Δ : Set (Y → U)} (π : Y → X), BoundedDef.Map Δ Γ π →
      ∀ r : Y → U, Term Δ r → Def V Δ (fun y => P (π y) (r y))) :
    Def V Γ (fun x => ∀ r, Mem V r (x' x) → P x r) :=
  forall_mem t (h Prod.fst (BoundedDef.Map.fst Γ id) Prod.snd (Term.snd _ _))

theorem through_small (l : Term Γ i') (r : Term Γ j') :
    Def V Γ (fun x => Levels.Through V (i' x) (j' x)) :=
  (Def.mem r l).or (Def.eq r l)

theorem zero_small (l : Term Γ i') : Def V Γ (fun x => Index.Zero V (i' x)) :=
  (exists_mem l (Def.eq (Term.snd _ id) (Term.snd _ id))).neg.congr (fun _ => by simp [Index.Zero])

theorem step_small (l : Term Γ i') (r : Term Γ j') :
    Def V Γ (fun x => Levels.Before V (i' x) (j' x)) :=
  (Def.mem l r).and (forall_mem r
    ((Def.mem (.snd _ _) (l.fst id)).or (Def.eq (.snd _ _) (l.fst id))))

theorem row_inside (tr : Head.Trans V P) (m : Mem V g P) (r : Levels.Row V g i a d t) :
    Mem V i P ∧ Mem V a P ∧ Mem V d P ∧ Mem V t P := by
  obtain ⟨_,l,_,_,e,h,f⟩ := r
  obtain ⟨a,b⟩ := below_pair tr (tr _ m _ l) e
  obtain ⟨c,z⟩ := below_pair tr b h
  exact ⟨a,c,below_pair tr z f⟩

theorem row_small (tr : Head.Trans V P) (m : Mem V g P) (l : Term Γ i')
    (v : Term Γ a') (d : Term Γ b') (t : Term Γ c') :
    Def V Γ (fun x => Levels.Row V g (i' x) (a' x) (b' x) (c' x)) := by
  let r := Term.snd Γ (id : U → U)
  let s := Term.snd (up Γ (id : U → U)) (id : U → U)
  let y := Term.snd (up (up Γ (id : U → U)) id) (id : U → U)
  apply (exists_mem (.const g) (exists_mem (.const P) (exists_mem (.const P)
    ((pair ((r.fst id).fst id) (((l.fst id).fst id).fst id) (s.fst id)).and
      ((pair (s.fst id) (((v.fst id).fst id).fst id) y).and
        (pair y (((d.fst id).fst id).fst id) (((t.fst id).fst id).fst id))))))).congr
  intro x
  constructor
  · rintro ⟨u,m,w,_,y,_,q⟩
    exact ⟨u,m,w,y,q⟩
  rintro ⟨u,b,w,y,k,q,e⟩
  have h := (below_pair tr (tr _ m _ b) k).2
  exact ⟨u,b,w,h,y,(below_pair tr h q).2,k,q,e⟩

theorem graph_small (m : Term Γ a') (f : Term Γ f') (i : Term Γ i') :
    Def V Γ (fun z => Val.Bounded.GraphOn V (a' z) (f' z) (i' z)) := by
  let σ := fun n : ℕ => if n = 8 then a' else if n = 9 then f' else i'
  have all (n) : Term Γ (σ n) := by unfold σ; split_ifs <;> assumption
  have l : Val.Bounded.Clean 8 := by unfold Val.Bounded.Clean; omega
  have r : Val.Bounded.Clean 9 := by unfold Val.Bounded.Clean; omega
  have s : Val.Bounded.Clean 10 := by unfold Val.Bounded.Clean; omega
  exact ⟨_,Val.Bounded.graph_small l r s,σ,all,fun _ => Val.Bounded.graph_real l r s⟩

theorem grows_small (H : HeadData V) (m : Term Γ a') (f : Term Γ f')
    (u : Term Γ x') (v : Term Γ v') :
    Def V Γ (fun z => Val.Bounded.Grows V H.omega (a' z) (f' z) (x' z) (v' z)) := by
  let σ := fun n : ℕ => if n = 8 then (fun _ : X => H.omega) else if n = 9 then a'
    else if n = 11 then f' else if n = 12 then x' else v'
  have all (n) : Term Γ (σ n) := by unfold σ; split_ifs <;> first | assumption | exact Term.const _
  exact ⟨_,Val.Bounded.grows_small,σ,all,fun _ => Val.Bounded.grows_real⟩

theorem same_empty (H : HeadData V) (p : Index.Zero V i)
    (h : Head.Ord V j) : Levels.Through V j i := by
  rcases PacketTower.compare H (PairLex.member_ord (omega_ord H)
    (PacketTower.numeral H (n:=0) p)) h with t|t|t
  · exact .inl t
  · exact .inr t
  exact (p _ t).elim

theorem defined_step (H : HeadData V) {P : U → Prop} (d : Def V {id} P)
    (h : Mem V n H.omega)
    (start : ∀ i, Index.Zero V i → P i)
    (step : ∀ i j, Mem V i n → Check.Succ V i j → P i → P j) : P n := by
  have o := PairLex.member_ord (omega_ord H) h
  refine PacketTower.induction H o d ?_ n (.inr rfl)
  intro j m ih
  have u := m.elim (fun s => omega_sub H n h _ s) (fun t => t.symm ▸ h)
  rcases Val.Bounded.decompose H u with z|⟨i,t,b⟩
  · exact start _ z
  exact step i j (m.down o t) b (ih _ t)

#print axioms row_small
#print axioms defined_step
end GapStudy.GapNext

