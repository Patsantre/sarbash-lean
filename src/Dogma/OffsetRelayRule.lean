import Dogma.OffsetRelay

set_option autoImplicit false
namespace Dogma.Offset.Relay





inductive Former where | first | previous | either
  deriving Repr, DecidableEq
inductive Clock where | first | acquisition | leave
  deriving Repr, DecidableEq

structure Policy where
  former : Former
  ground : Clock
  term : Clock

  birth : Option Clock := none
  deriving Repr, DecidableEq

structure Law where
  text : Joined.Text
  policy : Policy
  printed : text ≠ .could
  deriving Repr, DecidableEq

def owner (c : Chain) : Slot → Person
  | .one => c.first.move.next
  | .two => c.second.move.next

def previous (c : Chain) : Slot → Person
  | .one => c.first.move.old
  | .two => c.second.move.old

def accepts (p : Former) (c : Chain) (i : Slot) (a : Person) :=
  match p with
  | .first => a==c.first.move.old
  | .previous => a==previous c i
  | .either => a==c.first.move.old || a==previous c i

def Against (p : Former) (c : Chain) (i : Slot) (a : Person) :=
  (p≠.previous ∧ a=c.first.move.old) ∨ (p≠.first ∧ a=previous c i)

theorem accepts_iff (p c i a) : accepts p c i a=true ↔ Against p c i a := by
  cases p <;> simp [accepts,Against]

theorem separate {c z} (h : Trace c z) (p i a) (ok : Against p c i a) :
    a≠owner c i := by
  obtain ⟨_,_,ac,_,_,u,v⟩ := h
  have ab := (face u).1.2.2.2.2.1
  have bc := (face v).1.2.2.2.2.1
  cases i <;> rcases ok with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact ab
  · exact ab
  · exact ac
  · exact bc

def date (c : Chain) (d : Dates) (i : Slot) (a : Person) : Clock → Moment
  | .first => d.one
  | .acquisition => d.get i
  | .leave => if a=c.first.move.old then d.one else d.get i

def anchor (f : Facts) (d : Dates) (i j : Slot) :=
  date f.chain d i (f.sources.get j).claim.b.debtor

def datesPass (w : Law) (x : Source) (u : Clock → Moment) :=
  Cut.origin w.text.atCut x.proof (u w.policy.ground) &&
  Cut.before x.claim.term (u w.policy.term) &&
  match w.policy.birth with
  | none => true
  | some k => x.arisen.through (u k)



def DatesAllow (w : Law) (x : Source) (u : Clock → Moment) :=
  ((w.text=.list ∧ x.basis.earlier (u w.policy.ground)=true) ∨
   (w.text=.words ∧ x.basis.through (u w.policy.ground)=true)) ∧
  Cut.Prior x.claim.term (u w.policy.term) ∧
  ∀ k, w.policy.birth=some k → x.arisen.through (u k)=true

theorem dates_iff (w x u) : datesPass w x u=true ↔ DatesAllow w x u := by
  obtain ⟨t,p,g⟩ := w
  cases t
  · exact False.elim (g rfl)
  all_goals cases h : p.birth <;>
    simp [datesPass,DatesAllow,Cut.origin,Joined.Text.atCut,Source.proof,
      Cut.before_iff,h,and_assoc]

theorem sameNotice (w x u) (same : w.policy.ground=w.policy.term)
    (pureText : w.policy.birth=none) :
    datesPass w x u=Cut.atNotice w.text.atCut false x.proof (u w.policy.term) := by
  simp [datesPass,Cut.atNotice,same,pureText,Source.proof,Bool.and_comm]

def passive (f : Facts) : Claim :=
  { b:=f.chain.debt.b, term:=.on f.chain.debt.terms.due, bars:=f.stops }

def compatible (f : Facts) (a : Claim) :=
  Foreign.cashBond a.b && sameKind a (passive f)

def clear (f : Facts) (a : Claim) (t : Moment) :=
  ready a t && f.chain.debt.terms.due.through t && a.bars.isEmpty &&
  f.stops.isEmpty && !barred a t

theorem clear_eq (f a t n) :
    clear f a t = available {} ⟨passive f,a,n,none⟩ t := by
  simp [available,clear,passive,ready,due,barred,Option.any]



def readyAt (w : Law) (f : Facts) (d : Dates) (i j : Slot) (t : Moment) :=
  let x := f.sources.get j
  let a := x.claim
  d.one.through t && d.two.through t && t.through f.chain.asOf &&
  a.b.creditor==f.chain.debt.b.debtor && accepts w.policy.former f.chain i a.b.debtor &&
  compatible f a && Cut.ordered x.proof &&
  x.arisen.through t && clear f a t &&
  datesPass w x (anchor f d i j)

def Eligible (w : Law) (f : Facts) (d : Dates) (i j : Slot) (t : Moment) :=
  let x := f.sources.get j
  let a := x.claim
  d.one.through t=true ∧ d.two.through t=true ∧ t.through f.chain.asOf=true ∧
  a.b.creditor=f.chain.debt.b.debtor ∧ Against w.policy.former f.chain i a.b.debtor ∧
  a.b.conduct=.doAct ∧ (∃ k, a.b.object=.money k) ∧ a.b.object=f.chain.debt.b.object ∧
  x.basis.through x.arisen=true ∧ (∀ k,a.term=.on k → x.arisen.through k=true) ∧
  x.arisen.through t=true ∧ (a.permittedEarly=true ∨ Mature t a.term) ∧
  f.chain.debt.terms.due.through t=true ∧ a.bars=[] ∧ f.stops=[] ∧
  (¬∃ e, a.expiry=some e ∧ e.earlier t=true) ∧ DatesAllow w x (anchor f d i j)

theorem ready_iff (w f d i j t) : readyAt w f d i j t=true ↔ Eligible w f d i j t := by
  have kind (a : Claim) : compatible f a=true ↔
      a.b.conduct=.doAct ∧ (∃ k,a.b.object=.money k) ∧ a.b.object=f.chain.debt.b.object := by
    rw [compatible,Bool.and_eq_true,Foreign.cashBond_iff,kind_iff]
    exact ⟨fun ⟨⟨c,m⟩,e,_⟩ => ⟨c,m,e⟩,fun ⟨c,m,e⟩ => ⟨⟨c,m⟩,e,.inl m⟩⟩
  have empty (xs : List Stop) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  simp only [readyAt,Eligible,kind,Bool.and_eq_true,beq_iff_eq,accepts_iff,clear,
    ready,Bool.or_eq_true,due_iff,empty,Bool.not_eq_true',←barred_iff,
    Cut.ordered_iff,dates_iff,Source.proof,and_assoc]
  simp

structure Act where
  holder : Slot
  source : Slot
  doc : LocalKey.Document
  time : Moment
  deriving Repr, DecidableEq

def named (f : Facts) (a : Act) :=
  LocalKey.identify (index f a.holder a.source) a.doc

def addressed (f : Facts) (a : Act) :=
  let n := a.doc.n
  n.what.fromParty==f.chain.debt.b.debtor && n.what.toParty==owner f.chain a.holder &&
  n.what.received==some a.time && n.time.through a.time &&
  f.chain.second.move.date.through n.time && decide (0<n.what.amount)

def Presented (f : Facts) (a : Act) :=
  let n := a.doc.n
  LocalKey.Identifies (index f a.holder a.source) a.doc ∧
  n.what.fromParty=f.chain.debt.b.debtor ∧ n.what.toParty=owner f.chain a.holder ∧
  n.what.received=some a.time ∧ n.time.through a.time=true ∧
  f.chain.second.move.date.through n.time=true ∧ 0<n.what.amount

def allows (w : Law) (f : Facts) (d : Dates) (a : Act) :=
  (named f a).toOption.isSome && addressed f a &&
    readyAt w f d a.holder a.source a.time

def Permitted (w : Law) (f : Facts) (d : Dates) (a : Act) :=
  Presented f a ∧ Eligible w f d a.holder a.source a.time

theorem named_iff (f a) : (named f a).toOption.isSome=true ↔
    LocalKey.Identifies (index f a.holder a.source) a.doc := by
  have yes : (named f a).toOption.isSome=true ↔ ∃ n,named f a=.ok n := by
    cases named f a <;> simp [Except.toOption]
  rw [yes]
  simp [named,LocalKey.identified]

theorem allows_iff (w f d a) : allows w f d a=true ↔ Permitted w f d a := by
  simp [allows,Permitted,Presented,addressed,named_iff,ready_iff,and_assoc]

theorem exceptional {w f d a z} (h : Trace f.chain z) (ok : Permitted w f d a) :
    a.doc.n.what.toParty≠(f.sources.get a.source).claim.b.debtor ∧
    reciprocal (f.sources.get a.source).claim.b
      {f.chain.debt.b with creditor:=owner f.chain a.holder}=false := by
  have diff := separate h _ _ _ ok.2.2.2.2.2.1
  rw [ok.1.2.2.1]
  exact ⟨Ne.symm diff,by simp [reciprocal,diff]⟩

def proposal (f : Facts) (i j : Slot) (t : Moment) (uid amount : Nat) : Act :=
  let v := index f i j
  ⟨i,j,⟨⟨uid,v.leftDeal,t,⟨f.chain.debt.b.debtor,owner f.chain i,v.right,v.left,amount,some t⟩⟩,
    some v.rightDeal⟩,t⟩

theorem possible_iff (w f d i j t) (refs : distinct f=true) :
    readyAt w f d i j t=true ∧ f.chain.second.move.date.through t=true ↔
    ∃ q, Permitted w f d ⟨i,j,q,t⟩ := by
  rw [ready_iff]
  constructor
  · rintro ⟨g,u⟩
    exact ⟨(proposal f i j t (f.chain.first.move.id+f.chain.second.move.id+1) 1).doc,
      ⟨⟨apart refs i j,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,by simp [proposal,Moment.through],u,
        Nat.zero_lt_succ 0⟩,g⟩
  · rintro ⟨q,⟨_,_,_,_,a,b,_⟩,g⟩
    change q.n.time.through t=true at a
    change f.chain.second.move.date.through q.n.time=true at b
    refine ⟨g,?_⟩
    simp only [Moment.through_iff] at a b ⊢
    omega

end Dogma.Offset.Relay
