import Dogma.FaultConsistent
set_option autoImplicit false




namespace Dogma.Redress.Delay.Register

structure Paper where
  obligation : Key
  creditor : Person
  debtor : Person
  portion : Part
  refuses : Bool
  lost : LossOfInterest
  invokes : Option Key

abbrev Request := Item Paper
def context (e : Request) : InterestCase :=
  ⟨e.what.lost,e.what.portion,if e.what.refuses then
    some ⟨e.deal,e.what.obligation,e.what.creditor,e.what.debtor,e.time,false,true⟩ else none⟩

structure Showing where
  incident : Incident
  portion : Part
  loss : Loss
  known : Moment
  byLossOfInterest : Evidence
  byNotice : Option Key



inductive Link where | delay | interest | notice deriving DecidableEq, Repr
structure File where
  cut : Moment
  incident : Fault.File
  scope : Scope
  link : Link
  papers : List Showing

def relevant (t : Moment) (k : Key) (d : Showing) :=
  d.loss.id==k && d.known.through t

def only (m : File) (k : Key) :=
  match m.papers.filter (relevant m.cut k) with
  | [d] => some d
  | _ => none

theorem oneShowing (m k d) : only m k=some d ↔ m.papers.filter (relevant m.cut k)=[d] := by
  unfold only
  cases m.papers.filter (relevant m.cut k) with
  | nil => simp
  | cons y ys => cases ys <;> simp

theorem knownProof (m k d) (h : only m k=some d) :
    d ∈ m.papers ∧ d.loss.id=k ∧ d.known.through m.cut=true := by
  have member : d ∈ m.papers.filter (relevant m.cut k) := by
    rw [(oneShowing ..).mp h]; simp
  simpa [List.mem_filter,relevant] using member

def named (c : Calendar) (e : Request) :=
  e.deal==c.debt.deal && e.what.obligation==c.debt.key &&
  e.what.creditor==c.debt.creditor && e.what.debtor==c.debt.debtor

def connected (c : Calendar) (m : File) (e : Request) (d : Showing) :=
  match m.link with
  | .delay => true
  | .interest => d.byLossOfInterest==Evidence.yes && e.what.lost.occurred.through d.loss.atTime
  | .notice => used c (context e) m.cut && d.byNotice==some e.uid && e.time.through d.loss.atTime

def due (c : Calendar) (m : File) (e : Request) : Option Bond := do
  let k ← e.what.invokes
  let d ← only m k
  if named c e && e.time.through m.cut && d.incident==m.incident.breach &&
      d.portion==e.what.portion && d.loss.atTime.through d.known && connected c m e d
  then compensation m.scope c (context e) m.incident m.cut d.loss
  else none

def Causal (c : Calendar) (m : File) (e : Request) (d : Showing) : Prop :=
  match m.link with
  | .delay => True
  | .interest => d.byLossOfInterest=.yes ∧ e.what.lost.occurred.through d.loss.atTime=true
  | .notice => used c (context e) m.cut=true ∧ d.byNotice=some e.uid ∧ e.time.through d.loss.atTime=true

def Supports (c : Calendar) (m : File) (e : Request) (b : Bond) : Prop :=
  ∃ k, e.what.invokes=some k ∧ ∃ d, m.papers.filter (relevant m.cut k)=[d] ∧
  e.deal=c.debt.deal ∧ e.what.obligation=c.debt.key ∧ e.what.creditor=c.debt.creditor ∧
  e.what.debtor=c.debt.debtor ∧ e.time.through m.cut=true ∧ d.incident=m.incident.breach ∧
  d.portion=e.what.portion ∧ d.loss.atTime.through d.known=true ∧ Causal c m e d ∧
  optionAt c (context e) m.cut=true ∧ m.incident.breach.event.through e.what.lost.occurred=true ∧
  delayLoss c e.what.portion m.incident m.cut d.loss=some b ∧
  (m.scope=.autonomous ∨ ∃ r, (context e).letter=some r ∧
    reject .exclusion c e.what.portion e.what.lost.occurred m.cut r=true)

theorem affected (c m e d) : connected c m e d=true ↔ Causal c m e d := by
  cases h : m.link <;> simp [connected,Causal,h,and_assoc]

theorem due_iff (c m e b) : due c m e=some b ↔ Supports c m e b := by
  simp only [due,bind,Option.bind_eq_some,Defects.if_result,oneShowing,combination,
    named,affected,Bool.and_eq_true,beq_iff_eq,and_assoc,Supports]
  rfl

theorem reference (c m e b) (h : due c m e=some b) :
    e.what.invokes=some b.key ∧ ∃ d, only m b.key=some d ∧ d.portion=e.what.portion ∧
      newDuty m.incident.breach d.loss=b := by
  obtain ⟨k,ref,d,one,_,_,_,_,_,_,p,_,_,_,_,z,_⟩ := (due_iff ..).mp h
  have eq := ((Fault.attach ..).mp ((delay_iff ..).mp z).2.2.2).2.2.2
  have tag := (knownProof _ _ _ ((oneShowing ..).mpr one)).2.1
  have key : b.key=k := by rw [←eq]; exact tag
  rw [key]
  exact ⟨ref,d,(oneShowing ..).mpr one,p,eq⟩

theorem fixed (c c' m e e' b b') (p : due c m e=some b) (q : due c' m e'=some b')
    (h : e.what.invokes=e'.what.invokes) :
    b=b' ∧ e.what.portion=e'.what.portion := by
  obtain ⟨s,d,g,k,x⟩ := reference _ _ _ _ p
  obtain ⟨s',d',g',k',x'⟩ := reference _ _ _ _ q
  have eq := Option.some.inj (s.symm.trans (h.trans s'))
  rw [eq] at g
  cases Option.some.inj (g.symm.trans g')
  exact ⟨x.symm.trans x',k.symm.trans k'⟩

end Dogma.Redress.Delay.Register
