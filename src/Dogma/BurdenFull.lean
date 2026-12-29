import Dogma.BurdenPortions



set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Plural.BurdenSeveral.Portions
open External.Schedule ShareBack Contract Fraction Insolvent

def confirmed (r : Expense.Request) :=
  (Expense.alone r || fully r) && Foreign.money (Expense.duty r).object &&
    r.expense==.yes && r.full==.yes && Trace.ordered r.internal &&
    r.internal.all (fun e => !insideTransfer (Expense.duty r) r.x.asOf e) &&
    r.signatures.all (fun u => !Expense.active r u.deed)

structure SolePayer (r : Expense.Request) : Prop where
  payment : Expense.Paid r ∨ AllPaid r
  kind : ∃ k,(Expense.duty r).object=.money k
  cost : r.expense=.yes
  full : r.full=.yes
  ordered : Trace.Admissible r.internal
  earlier : ∀ e∈r.internal,insideTransfer (Expense.duty r) r.x.asOf e=false
  terms : ∀ d,¬ Expense.Applies r d

theorem confirmed_iff (r) : confirmed r=true ↔ SolePayer r := by
  have z : (r.signatures.all fun u => !Expense.active r u.deed)=true ↔
      ∀ d,¬ Expense.Applies r d := by
    simp only [List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expense.applicable]
    exact ⟨fun h d g =>
      let ⟨a,m,s⟩ := Expense.signed _ _ g
      h a m (s.symm ▸ g),fun h a _ => h a.deed⟩
  simp only [confirmed,Bool.and_eq_true,Bool.or_eq_true,Expense.identified,fully_iff,
    beq_iff_eq,Foreign.money_iff,Trace.ordered_iff,z,List.all_eq_true,
    Bool.not_eq_true',and_assoc]
  exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,
    fun h => ⟨h.payment,h.kind,h.cost,h.full,h.ordered,h.earlier,h.terms⟩⟩

theorem old_iff (r) (h : External.toAll r.x.c=true) :
    confirmed r=Expense.standard r := by
  apply Bool.eq_iff_iff.mpr
  rw [confirmed_iff,Expense.ordinary]
  constructor
  · intro g
    have p := g.payment.resolve_right (fun e => Bool.noConfusion (e.distinctRights.symm.trans h))
    exact ⟨⟨p,g.kind,g.cost,g.full,g.ordered,g.earlier⟩,g.terms⟩
  rintro ⟨⟨p,k,c,f,o,e⟩,t⟩
  exact ⟨.inl p,k,c,f,o,e,t⟩

theorem joint {r} (g : SolePayer r) :
    External.fromAll r.x.c=true ∧ r.payer∈Expense.names r ∧
    External.Valid r.x ∧ ∃ z,World r.x z := by
  rcases g.payment with h|h
  · have v := h.2.2.2.2.1
    exact ⟨h.1,h.2.2.1,v,present _ v⟩
  exact ⟨h.solidarity,h.payer,(participants h).2⟩

theorem release {r} (g : SolePayer r) (p k) (e : External.about r.x.c p k=true) :
    External.Schedule.balance r.x p k=some 0 ∧
    watch r.x p k (External.Portion.payer r.payer)=some
      (if External.toAll r.x.c then Expense.size r else due r k) := by
  rcases g.payment with h|h
  · rw [h.2.1,if_pos rfl]; exact Expense.everyone _ h p k e
  rw [h.distinctRights,if_neg (by decide)]
  exact ⟨(everyPair h p k e).2.1,(everyPair h p k e).2.2.1⟩

def initial (r : Expense.Request) (p : Person) :=
  if confirmed r && decide (p∈Expense.othersDue r) then some (Expense.unit r) else none

theorem initial_iff (r p q) : initial r p=some q ↔
    SolePayer r ∧ p∈Expense.names r ∧ p≠r.payer ∧ q=Expense.unit r := by
  rw [initial,ite_some_none_eq_some]
  simp [Expense.othersDue,confirmed_iff,List.mem_filter,and_assoc,eq_comm (a:=Expense.unit r)]

def qualifies (a : Dossier) := confirmed a.r && continuation a

structure Eligible (a : Dossier) : Prop where
  paid : SolePayer a.r
  divisible : Active.wholeThing (External.group a.r.x.c) = false
  later : ∀ d,¬ Expense.Applies (termsAt a.r a.cut) d
  verified : Verified a
  order : regular (book a) a.cut a.seen = true
  bound : returned a * (Expense.names a.r).length ≤ (Expense.duty a.r).face
  entries : Windup.Record (file (book a) a.cut (Expense.duty a.r).face)
  closed : Windup.Closed a.endOf.closing a.cut a.seen
  ordinaryEnd : a.endOf.noSpecial = .yes

theorem qualifies_iff (a) : qualifies a=true ↔ Eligible a := by
  simp only [qualifies,continuation,Bool.and_eq_true,confirmed_iff,Bool.not_eq_true',noPact_iff,
    evidence_iff,decide_eq_true_eq,Windup.records,beq_iff_eq,Windup.normal,and_assoc]
  exact ⟨fun ⟨u,v,w,x,y,z,i,j,k⟩ => ⟨u,v,w,x,y,z,i,j,k⟩,
    fun h => ⟨h.paid,h.divisible,h.later,h.verified,h.order,h.bound,
      h.entries,h.closed,h.ordinaryEnd⟩⟩

theorem originOfLoss {a} (h : Eligible a) :
    a.endOf.openFor≠a.r.payer ∧ a.endOf.openFor∈Expense.names a.r ∧
    a.endOf.noOtherTerms=.yes ∧ a.endOf.bankruptcy=.yes ∧
    a.endOf.openAt.earlier a.endOf.closing.when=true ∧
    a.endOf.registry=a.endOf.closing.id ∧ a.endOf.openFor=a.endOf.closing.entity ∧
    a.endOf.closing.kind=.liquidation ∧ a.endOf.closing.when.through a.cut=true ∧
    a.cut.through a.seen=true ∧ initial a.r a.endOf.openFor=some (Expense.unit a.r) := by
  obtain ⟨_,o,n,i,_,u,b,r,e,k,c,s⟩ := (facts ..).mp h.order
  exact ⟨n,i,o,b,u,r,e,k,c,s,(initial_iff ..).mpr ⟨h.paid,i,n,rfl⟩⟩

theorem family {a} (h : Eligible a) :
    Many.Distinct (figures a).people ∧
    (figures a).people.length + 1 = (Expense.names a.r).length ∧
    0 < (figures a).people.length ∧ a.r.payer ∈ (figures a).people := by
  have f : Frame (Expense.duty a.r) :=
    ((JointDuty.determined_iff ..).mp (joint h.paid).1).1
  have i := (member a a.r.payer).mpr ⟨(joint h.paid).2.1,Ne.symm (originOfLoss h).1⟩
  have table := (computed (Expense.names a.r) 1).1
  have n := ShareBack.count (equalTable (Expense.names a.r) 1) a.endOf.openFor
    (by rw [table]; exact f.1) (by rw [table]; exact (originOfLoss h).2.1)
  refine ⟨by rw [people_eq]; exact distinctFilter f.1 _,?_,?_,i⟩
  · change ((others a.endOf.openFor (equalTable (Expense.names a.r) 1)).map Prod.fst).length+1=_
    rw [List.length_map,n]
    simp [equalTable]
  · cases u : (figures a).people with
    | nil => rw [u] at i; contradiction
    | cons => exact Nat.zero_lt_succ _

theorem amounts {a} (h : Eligible a) : Allocation a (figures a) := by
  have n := (family h).2.1
  exact ⟨people_eq _,rfl,rfl,Nat.sub_add_cancel h.bound,rfl,rfl,n,
    (Risk.combined _ _ _ _ n h.bound).2⟩

end Dogma.Plural.BurdenSeveral.Portions
