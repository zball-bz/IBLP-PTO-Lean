import GapBridge.ReadLift

/-!
Generalization to arbitrary positive external dimension.
Adapted from OneYTruth/Gap/GOneReadReflect.lean in Phyrion1343/WO-PTO-Lean,
revision e198ad45ffc3c8cc697eee354471cd58da20998b, Apache-2.0.
-/
namespace OmegaY.PTO.Gap.Thin.ParamRead
open OneY.PairPTO OneY.PairPTO.ACA OneY.PairPTO.ACA.Second
open Function Formula Reduct InternalHull TupleCode Enumeration BoundedDef
open _root_.OmegaY.PTO.Gap.Thin.Canonical
open OmegaY.Keys (Key)
open ParameterRows (Edges Prices Restricted Allowed)
open GOneRead (L lcode point labels labels_inj number_point def_L projections decode_l
  shift wide pad pad_point pad_mono pad_bound pad_start pad_shift to_code down_equation strict lower drop_code)
variable {k : ℕ} {U X Y : Type} {V : ℕ → U → U → Prop} {Γ : Set (X → U)} {Δ : Set (Y → U)}
  {H : HeadData V} {A : Raw (Tests V)} {T : Fin 1 → U}
  {R : Edges H k} {E : Axis H} {g : Old V}
  {e : Num V ≃ Set.Iic E} {N : Num V}
noncomputable section
theorem reflect (F : Frame V (fun _ => True))
    (h : letI := numOrder H; KeyDecode.Numbers A)
    (law : PA.PairLaw A (PA.numbers A)) (mix : NatPlus.Mixed H A)
    (rep : RowMatrix.Represents H A T R) (rows : Restricted H N A R)
    (hi : E < a H) (list : Lists H g.val e) :
    (readTable h R N e).Reflect := by
  letI := numOrder H
  have test (i j) : Param.vocab (Tests V) (k+1) N (lcode A e) (acode h R N e) 2 i j ↔ i < j :=
    h.agree i j
  have ord (x y) : Param.vocab (Tests V) (k+1) N (lcode A e) (acode h R N e) 0 x y ↔ L e x y :=
    decode_l A e x y
  have read := decode_a h R N e
  intro n c K θ β f z cn defz inc low ctrl
  subst z
  have cn' := (test _ _).mp cn
  have high (i) (l : i < n) : γ H < labels A e f i :=
    ((ord _ _).mp (low _ ((test _ _).mpr l))).1
  have less (i j) (l : i < j) (p : j < n) : labels A e f i < labels A e f j :=
    ((ord _ _).mp (inc _ _ ((test _ _).mpr l) ((test _ _).mpr p))).2
  have bound (i) (l : i < n) : labels A e f i < (e β).val :=
    ((ord _ _).mp (low _ ((test _ _).mpr l))).2
  let m := shift H (wide A N) n
  let v : Tuple m (Axis H) := fun i => pad A e N f i.val
  let p : Prices H k := price H K (unpack h e θ)
  let d := table R (e β).val p v
  obtain ⟨w,ok,fixed⟩ := lift F h law mix rep rows hi list cn' high less bound
    (p:=p) ((read _ _ _ _).mp ctrl).2.2
  change Holds (DiagramCode.language H A (k+2) 1) R d w (labels A e f c) at ok
  change Freeze (labels A e f c) v w at fixed
  let D := TupleLookup.definitionOf H A F h.zero h.succ law mix
  obtain ⟨u,code⟩ := drop_code F h D hi list (wide A N) n w ok.code
    (fun i => (ok.low i).trans_le (e _).property)
  let j := fun i (l : i < n) => (⟨shift H (wide A N) i,GOneRead.strict H (wide A N) l⟩ : Ix m)
  have vj (i) (l : i < n) : v (j i l) = labels A e f i := pad_shift h N f _
  have wj (i) (l : i < n) : w (j i l) = labels A e u i := (code i l).symm
  have sm : A.S N < m := (h.step _).trans_le (GOneRead.lower H (wide A N) n)
  let sentinel : Ix m := ⟨_,sm⟩
  have vs : v sentinel = γ H := pad_start h e _ _
  have ws : w sentinel = γ H := (fixed sentinel (vs.trans_lt (high c cn'))).trans vs
  have raised (i) (l : i < n) : γ H < labels A e u i := by
    rw [← ws,← wj i l]
    exact ok.mono (show sentinel < j i l from (h.step _).trans_le (GOneRead.lower H (wide A N) i))
  let anchor := fun k (l : k ≤ N) => (⟨k,((h.lt_succ _ _).mpr l).trans sm⟩ : Ix m)
  have va (k) (l : k ≤ N) : v (anchor k l) = number H k := by
    change pad A e N f k = _
    rw [pad,if_pos ((h.lt_succ _ _).mpr l)]
  have wa (k) (l : k ≤ N) : w (anchor k l) = number H k :=
    (fixed _ ((va k l).trans_lt ((number_lt H k).trans (high c cn')))).trans (va k l)
  refine ⟨u,?_,?_,?_,?_,?_⟩
  · intro i j' ij jn
    have lj := (test _ _).mp jn
    have l := (test _ _).mp ij
    have li := l.trans lj
    refine (ord _ _).mpr ⟨raised i li,?_⟩
    change labels A e u i < labels A e u j'
    rw [← wj i li,← wj j' lj]
    exact ok.mono (show j i li < j j' lj from GOneRead.strict H (wide A N) l)
  · intro i ic
    have l := (test _ _).mp ic
    have li := l.trans cn'
    apply labels_inj (e:=e)
    change labels A e u i = labels A e f i
    rw [← wj i li,← vj i li]
    exact fixed _ ((vj i li).trans_lt (less _ _ l cn'))
  · intro i l
    have li := (test _ _).mp l
    exact (ord _ _).mpr ⟨raised i li, (wj i li).symm.trans_lt (ok.low _)⟩

  · intro b p' q x y xn yn mv edge
    obtain ⟨hb,_,r⟩ := (read _ _ _ _).mp edge
    have lx := (test _ _).mp xn
    have ly := (test _ _).mp yn
    obtain ⟨tt,pv,pw⟩ := together h mv v w j vj wj _ (va b hb) (wa b hb)
    refine (read _ _ _ _).mpr ⟨hb,raised x lx,?_⟩
    have inner : d.inner 0 tt (j x lx) (j y ly) := by
      simp only [d,table]
      rw [pv,vj x lx,vj y ly]
      exact r
    have ans := ok.inner _ _ _ _ inner
    rw [pw,wj x lx,wj y ly] at ans
    exact ans
  · intro b p' q x xn mv earlier edge
    obtain ⟨hb,_,r⟩ := (read _ _ _ _).mp edge
    have lx := (test _ _).mp xn
    obtain ⟨tt,pv,pw⟩ := together h mv v w j vj wj _ (va b hb) (wa b hb)
    refine (read _ _ _ _).mpr ⟨hb,raised x lx,?_⟩
    have ends : d.ends 0 tt (j x lx) := by
      simp only [d,table]
      rw [pv,vj x lx]
      refine ⟨price_lower ?_,r⟩
      rcases earlier with t|⟨a,b⟩
      · exact .inl ((test _ _).mp t)
      exact .inr ⟨a,key_lt h b⟩
    have ans := ok.ends _ _ _ ends
    rw [pw,wj x lx] at ans
    exact ans

end
#print axioms reflect
end OmegaY.PTO.Gap.Thin.ParamRead
