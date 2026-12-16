/- Adapted from OneYTruth/Gap/{TruthAbsolute,HistoryAbsolute,HistoryWindow}.lean, Phyrion1343/WO-PTO-Lean
   b4dc2463930f30eea58652e6055ad94e9380e1be, Apache-2.0, see
   ../LICENSE-WO-PTO-Lean. Here only KP and its natural number
   object are used. No HeadData structure is assumed. -/
import KPLevels.Valuation

namespace OmegaY.PTO.Gap.Thin
open Reduct Levels Truth GapStudy.Separation
variable {U W : Type} {V : ℕ → U → U → Prop} {T : ℕ → W → W → Prop}

namespace Parse.Passage
variable (B : Passage V T)

theorem kp_append (G : Core T) (g v x : U) :
    Val.Append V v x g ↔ Val.Append T (B.e v) (B.e x) (B.e g) := by
  constructor
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    refine ⟨_,(B.finite _).mp h,(B.onDomain _ _).mp d,
      ⟨_,(B.mem _ _).mp m,(B.pair _ _ _).mp p⟩,?_⟩
    intro u
    constructor
    · intro a
      obtain ⟨u,rfl⟩ := B.down _ _ a
      exact ((all u).mp ((B.mem _ _).mpr a)).imp (B.mem _ _).mp (B.pair _ _ _).mp
    · rintro (l|q)
      · obtain ⟨u,rfl⟩ := B.down _ _ l
        exact (B.mem _ _).mp ((all _).mpr (.inl ((B.mem _ _).mpr l)))
      have e := G.same_pair ((B.pair _ _ _).mp p) q
      exact e ▸ (B.mem _ _).mp m
  · rintro ⟨n,h,d,⟨z,m,p⟩,all⟩
    obtain ⟨z,rfl⟩ := B.down _ _ m
    obtain ⟨n,rfl⟩ := (B.coords p).1
    exact ⟨_,(B.finite _).mpr h,(B.onDomain _ _).mpr d,
      ⟨_,(B.mem _ _).mpr m,(B.pair _ _ _).mpr p⟩,
      fun u => (B.mem _ _).trans ((all _).trans
        (or_congr (B.mem _ _).symm (B.pair _ _ _).symm))⟩

theorem kp_someValue (G : Core T) (a d t p v : U) :
    Truth.SomeValue V a d t p v ↔ Truth.SomeValue T (B.e a) (B.e d) (B.e t) (B.e p) (B.e v) := by
  constructor
  · rintro ⟨x,u,l,b,q,g⟩
    exact ⟨_,_,(B.mem _ _).mp l,(B.mem _ _).mp b,(B.kp_append G _ _ _).mp q,(B.entry _ _ _).mp g⟩
  · rintro ⟨x,u,l,b,q,g⟩
    obtain ⟨x,rfl⟩ := B.down _ _ l
    obtain ⟨u,rfl⟩ := B.down _ _ b
    exact ⟨_,_,(B.mem _ _).mpr l,(B.mem _ _).mpr b,(B.kp_append G _ _ _).mpr q,
      (B.entry _ _ _).mpr g⟩

theorem kp_eval (G : Core T) (a d t f v n : U) :
    Truth.Eval V a d t f v n ↔
    Truth.Eval T (B.e a) (B.e d) (B.e t) (B.e f) (B.e v) (B.e n) := by
  unfold Truth.Eval
  simp only [B.node,B.atom,B.entry,B.conj,B.kp_someValue G]
  constructor
  · rintro ⟨p,k⟩
    exact ⟨_,k⟩
  · rintro ⟨p,k⟩
    have l : ∃ z, B.e z = p := by
      rcases k with ⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩|⟨b,_⟩ <;> exact (B.payload b).2
    obtain ⟨z,rfl⟩ := l
    exact ⟨z,k⟩

theorem kp_defines (G : Core T) (b w s f p x : U) :
    Defines V (Truth.tests V) b w s f p x ↔
    Defines T (Truth.tests T) (B.e b) (B.e w) (B.e s) (B.e f) (B.e p) (B.e x) := by
  unfold Defines
  apply B.members_iff
  · intro y
    apply and_congr (B.mem _ _)
    apply B.exists_mem
    intro q
    exact and_congr (B.kp_append G _ _ _) (B.entry _ _ _)
  exact fun _ h => B.down _ _ h.1

end Parse.Passage

namespace Parse.Window
variable (G : Core T) (B : Window V T) [Nonempty W]
include G

theorem kp_domain (a d : U) :
    Val.Domain V a d ↔ Val.Domain T (B.e a) (B.e d) := by
  have empty := B.exists_mem (P := Val.Empty V) (Q := Val.Empty T) d B.vacant
  have add := B.forall_mem (P := fun f => ∀ x, Mem V x a →
      ∃ w, Mem V w d ∧ Val.Append V f x w)
    (Q := fun f => ∀ x, Mem T x (B.e a) → ∃ w, Mem T w (B.e d) ∧ Val.Append T f x w) d
    (fun f => B.forall_mem _ (fun x => B.exists_mem _ (fun w => B.kp_append G w f x)))
  constructor
  · rintro ⟨c,e,r⟩
    apply (Valuation.complete G).mpr
    refine ⟨?_,empty.mp e,add.mp r⟩
    intro f l
    obtain ⟨f,rfl⟩ := B.down _ _ l
    exact (B.functionTo _ _).mp ((c _).mp ((B.mem _ _).mpr l))
  rintro ⟨c,e,r⟩
  exact ⟨fun f => (B.mem _ _).trans ((c _).trans (B.functionTo a f).symm),
    empty.mpr e,add.mpr r⟩

theorem kp_row_absolute (a d t : U) :
    RowTest V a d t ↔ RowTest T (B.e a) (B.e d) (B.e t) := by
  have adm := B.admissible
  have pre := @admissible_preimage U W V T B
  have dom := B.kp_domain G a d
  constructor
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mp l,?_,?_⟩
    · intro z m
      obtain ⟨z,rfl⟩ := B.down _ _ m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mpr m)
      exact ⟨_,_,_,(B.pair _ _ _).mp p,(adm _ _ _ _).mp b⟩
    intro f v n h
    obtain ⟨f,v,n,rfl,rfl,rfl,b⟩ := pre h
    exact (B.entry _ _ _).symm.trans ((r _ _ _ b).trans (B.toPassage.kp_eval G _ _ _ _ _ _))
  · rintro ⟨l,c,r⟩
    refine ⟨dom.mpr l,?_,?_⟩
    · intro z m
      obtain ⟨f,v,n,p,b⟩ := c _ ((B.mem _ _).mp m)
      obtain ⟨f,v,n,rfl,rfl,rfl,h⟩ := pre b
      exact ⟨_,_,_,(B.pair _ _ _).mpr p,h⟩
    intro f v n h
    exact (B.entry _ _ _).trans ((r _ _ _ ((adm _ _ _ _).mp h)).trans
      (B.toPassage.kp_eval G _ _ _ _ _ _).symm)

omit [Nonempty W] in
theorem kp_def_absolute (a b d t : U) :
    Def V (tests V) a b d t ↔ Def T (tests T) (B.e a) (B.e b) (B.e d) (B.e t) := by
  have legal := B.legal_absolute b d
  have decode := @legal_preimage U W V T B b d
  have defines := B.toPassage.kp_defines G b d t
  constructor
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨x,rfl⟩ := B.down _ _ m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mpr m)
      exact ⟨_,_,(legal _ _).mp l,(defines _ _ _).mp q⟩
    intro f p l
    obtain ⟨f,p,rfl,rfl,h⟩ := decode l
    obtain ⟨x,r,q⟩ := z f p h
    exact ⟨_,(B.mem _ _).mp r,(defines _ _ _).mp q⟩
  · rintro ⟨u,z⟩
    constructor
    · intro x m
      obtain ⟨f,p,l,q⟩ := u _ ((B.mem _ _).mp m)
      obtain ⟨f,p,rfl,rfl,h⟩ := decode l
      exact ⟨_,_,h,(defines _ _ _).mpr q⟩
    intro f p l
    obtain ⟨x,r,q⟩ := z _ _ ((legal _ _).mp l)
    obtain ⟨x,rfl⟩ := B.down _ _ r
    exact ⟨_,(B.mem _ _).mpr r,(defines _ _ _).mpr q⟩

omit [Nonempty W] in
theorem kp_successor_absolute (g i a : U) :
    Successor V (tests V) g i a ↔ Successor T (tests T) (B.e g) (B.e i) (B.e a) := by
  have r (j : U) := B.forall_row (P := Def V (tests V) a)
    (Q := Def T (tests T) (B.e a)) g j (kp_def_absolute G B a)
  constructor
  · intro s j l
    obtain ⟨j,rfl⟩ := B.down _ _ l.1
    exact (r j).mp (s _ ((B.before _ _).mpr l))
  intro s j l
  exact (r j).mpr (s _ ((B.before _ _).mp l))

theorem kp_check_absolute (η g i a v t : U) :
    CheckRow V (tests V) η g i a v t ↔ CheckRow T (tests T) (B.e η) (B.e g) (B.e i) (B.e a) (B.e v) (B.e t) := by
  exact and_congr (B.through _ _) (and_congr (B.single _ _ _ _ _)
    (and_congr (kp_row_absolute G B _ _ _)
      (and_congr (imp_congr (B.vacant _) (B.vacant _))
        (and_congr (B.limit _ _ _) (kp_successor_absolute G B _ _ _)))))

theorem kp_rows_absolute (η g : U) :
    Levels.Rows V (tests V) η g ↔ Levels.Rows T (tests T) (B.e η) (B.e g) := by
  have test := kp_check_absolute G B η g
  constructor
  · intro s i a v t h
    obtain ⟨⟨i,rfl⟩,⟨a,rfl⟩,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage h
    exact (test _ _ _ _).mp (s _ _ _ _ ((B.record _ _ _ _ _).mpr h))
  intro s i a v t h
  exact (test _ _ _ _).mpr (s _ _ _ _ ((B.record _ _ _ _ _).mp h))

theorem kp_history_absolute (η g a : U) :
    Levels.History V (tests V) η g a ↔ Levels.History T (tests T) (B.e η) (B.e g) (B.e a) := by
  refine and_congr (B.ordinal _) (and_congr (B.clean _ _) (and_congr (B.total _ _)
    (and_congr (kp_rows_absolute G B _ _) ?_)))
  constructor
  · rintro ⟨v,t,m⟩
    exact ⟨_,_,(B.record _ _ _ _ _).mp m⟩
  rintro ⟨v,t,m⟩
  obtain ⟨_,_,⟨v,rfl⟩,⟨t,rfl⟩⟩ := B.record_preimage m
  exact ⟨v,t,(B.record _ _ _ _ _).mpr m⟩

#print axioms kp_history_absolute
end Parse.Window
end OmegaY.PTO.Gap.Thin
