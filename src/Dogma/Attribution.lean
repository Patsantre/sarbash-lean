import Dogma.Instalments



set_option autoImplicit false
namespace Dogma.Actor

structure Employment where
  staff : Person
  employer : Person
  debt : Key
  deal : Deal
  onDuty : Bool
  fromTime : Moment
  untilTime : Option Moment
  deriving DecidableEq, Repr

def inService (j : Employment) (b : Bond) (x : Item Delivery) :=
  j.staff == x.what.giver && j.employer == b.debtor && j.deal == b.deal &&
  x.deal == j.deal && j.debt == b.key && x.what.forKey == j.debt && j.onDuty &&
  j.staff != b.creditor && j.staff != b.debtor && j.fromTime.through x.time &&
    j.untilTime.all (x.time.earlier ·)

def Service (j : Employment) (b : Bond) (x : Item Delivery) :=
  j.staff = x.what.giver ∧ j.employer = b.debtor ∧ j.deal = b.deal ∧
  x.deal = j.deal ∧ j.debt = b.key ∧ x.what.forKey = j.debt ∧ j.onDuty = true ∧
  j.staff≠b.creditor ∧ j.staff≠b.debtor ∧ j.fromTime.through x.time=true ∧
    ∀ d, j.untilTime=some d → x.time.earlier d=true

theorem service_iff (j : Employment) (b : Bond) (x : Item Delivery) :
    inService j b x = true ↔ Service j b x := by
  cases h : j.untilTime <;> simp [inService,Service,and_assoc,h,Option.all]

def actor (jobs : List Employment) (b : Bond) (x : Item Delivery) :=
  if jobs.any (fun j => inService j b x) then b.debtor else x.what.giver

theorem own_act (jobs : List Employment) (b : Bond) (x : Item Delivery) :
    actor jobs b x = b.debtor ↔ x.what.giver = b.debtor ∨ ∃ j ∈ jobs, Service j b x := by
  unfold actor
  simp only [← service_iff,← List.any_eq_true]
  split <;> simp_all

def attributed (jobs : List Employment) (b : Bond) (x : Item Delivery)
    (causedFailure : Bool) :=
  jobs.any (fun j => inService j b x) && causedFailure

theorem failure_iff (jobs : List Employment) (b : Bond) (x : Item Delivery) (a : Bool) :
    attributed jobs b x a = true ↔ (∃ j ∈ jobs, Service j b x) ∧ a = true := by
  simp [attributed,List.any_eq_true,service_iff]



structure Order where
  giver : Person
  performer : Person
  toWhom : Person
  debt : Key
  internalDeal : Deal
  internalKey : Key
  termsRequire : Bool
  agreed : Bool
  deriving DecidableEq, Repr

def instructs (b : Bond) (x : Item Delivery) (z : Item Order) :=
  z.deal == b.deal && z.what.giver == b.debtor && z.what.performer == x.what.giver &&
  z.what.toWhom == b.creditor && z.what.debt == b.key &&
  z.time.through x.time && (z.what.termsRequire || z.what.agreed)

def Instruction (b : Bond) (x : Item Delivery) (z : Item Order) :=
  z.deal = b.deal ∧ z.what.giver = b.debtor ∧ z.what.performer = x.what.giver ∧
  z.what.toWhom = b.creditor ∧ z.what.debt = b.key ∧ z.time.through x.time = true ∧
  (z.what.termsRequire = true ∨ z.what.agreed = true)

theorem instructions_iff (b : Bond) (x : Item Delivery) (z : Item Order) :
    instructs b x z = true ↔ Instruction b x z := by
  simp [instructs,Instruction,and_assoc]

structure Frame where
  principal : Bond
  proposal : Item Delivery
  jobs : List Employment := []
  directions : List (Item Order) := []
  deriving DecidableEq, Repr

def Frame.remote (r : Frame) :=
  actor r.jobs r.principal r.proposal != r.principal.debtor &&
    r.proposal.what.giver != r.principal.creditor

def Outsider (r : Frame) :=
  r.proposal.what.giver ≠ r.principal.debtor ∧
  (¬∃ j ∈ r.jobs, Service j r.principal r.proposal) ∧
  r.proposal.what.giver ≠ r.principal.creditor

theorem remote_iff (r : Frame) : r.remote = true ↔ Outsider r := by
  simp [Frame.remote,Outsider,own_act,not_or,and_assoc]



def opened (r : Frame) := r.directions.filter fun x => x.time.through r.proposal.time
def Frame.intact (r : Frame) :=
  Trace.ordered (opened r) &&
  (opened r).all (fun z => z.uid != r.proposal.uid &&
    (!instructs r.principal r.proposal z || z.time.earlier r.proposal.time))

theorem intact_iff (r : Frame) : r.intact=true ↔
    Trace.Admissible (opened r) ∧ ∀ z ∈ opened r,
      z.uid≠r.proposal.uid ∧
      (Instruction r.principal r.proposal z → z.time.earlier r.proposal.time=true) := by
  have u (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by cases p <;> simp
  simp only [Frame.intact,Trace.ordered_iff,Bool.and_eq_true,List.all_eq_true,
    u,instructions_iff,bne_iff_ne]

def Frame.assigned (r : Frame) :=
  r.intact && r.directions.any (instructs r.principal r.proposal)

def Commissioned (r : Frame) :=
  r.intact=true ∧ ∃ e ∈ r.directions, Instruction r.principal r.proposal e

theorem assigned_iff (r : Frame) : r.assigned = true ↔ Commissioned r := by
  simp [Frame.assigned,Commissioned,List.any_eq_true,instructions_iff]

theorem visibleOrder (r : Frame) (q : Commissioned r) :
    Trace.Admissible (opened r) ∧
    ∃ z ∈ r.directions, Instruction r.principal r.proposal z ∧
      z.uid≠r.proposal.uid ∧ z.time.earlier r.proposal.time=true := by
  obtain ⟨e,h,v⟩ := q.2
  obtain ⟨a,b⟩ := (intact_iff ..).mp q.1
  have t := b e (List.mem_filter.mpr ⟨h,v.2.2.2.2.2.1⟩)
  exact ⟨a,e,h,v,t.1,t.2 v⟩

def Frame.asDebtor (r : Frame) : Item Delivery :=
  {r.proposal with what:={r.proposal.what with giver:=r.principal.debtor}}

def Frame.same (r : Frame) := r.principal.direct r.asDebtor &&
  decide (r.proposal.what.units ≤ r.principal.units)

def Same (r : Frame) :=
  Qualifies r.principal r.asDebtor ∧ r.proposal.what.units ≤ r.principal.units

theorem same_iff (r : Frame) : r.same = true ↔ Same r := by
  simp [Frame.same,Same,direct_iff]


theorem no_new_debtor (r : Frame) (h : r.remote = true) :
    r.principal.answer.against ≠ r.proposal.what.giver := by
  exact Ne.symm ((remote_iff r).mp h).1



def aligned (r : Frame) (b : Bond) :=
  r.intact && r.directions.all fun z =>
    !instructs r.principal r.proposal z ||
      (z.uid != r.proposal.uid && z.time.earlier r.proposal.time &&
        z.what.internalDeal==b.deal && z.what.internalKey==b.key)
def Aligned (r : Frame) (b : Bond) :=
  r.intact=true ∧ ∀ z ∈ r.directions, Instruction r.principal r.proposal z →
    z.uid≠r.proposal.uid ∧ z.time.earlier r.proposal.time=true ∧
    z.what.internalDeal=b.deal ∧ z.what.internalKey=b.key
theorem aligned_iff (r b) : aligned r b=true ↔ Aligned r b := by
  have u (p q : Bool) : (!p || q)=true ↔ (p=true → q=true) := by cases p <;> simp
  simp only [aligned,Aligned,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true,u,
    instructions_iff,bne_iff_ne,beq_iff_eq,and_assoc]

def internal (r : Frame) (b : Bond) :=
  r.remote && r.same && b.key != r.principal.key && b.debtor == r.proposal.what.giver &&
  b.creditor == r.principal.debtor && b.object == r.proposal.what.object && b.conduct == .doAct &&
  aligned r b && r.directions.any (fun z => instructs r.principal r.proposal z && z.what.internalDeal == b.deal &&
    z.what.internalKey == b.key)

def Triangle (r : Frame) (b : Bond) :=
  Outsider r ∧ Same r ∧ b.key ≠ r.principal.key ∧ b.debtor = r.proposal.what.giver ∧
  b.creditor = r.principal.debtor ∧ b.object = r.proposal.what.object ∧ b.conduct = .doAct ∧
  Aligned r b ∧ ∃ z ∈ r.directions, Instruction r.principal r.proposal z ∧ z.what.internalDeal = b.deal ∧
    z.what.internalKey = b.key

theorem triangle_iff (r : Frame) (b : Bond) :
    internal r b = true ↔ Triangle r b := by
  simp [internal,Triangle,aligned_iff,remote_iff,same_iff,List.any_eq_true,instructions_iff,and_assoc]

theorem outward (r b) (h : Triangle r b) : Commissioned r := by
  obtain ⟨_,_,_,_,_,_,_,⟨intact,_⟩,z,m,i,_⟩ := h
  exact ⟨intact,z,m,i⟩

theorem oneObligation (r b c) (x : Triangle r b) (y : Triangle r c) :
    b.deal=c.deal ∧ b.key=c.key := by
  obtain ⟨_,_,_,_,_,_,_,_,z,m,h,d,k⟩ := x
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := y
  obtain ⟨_,_,u,v⟩ := ok.2 z m h
  exact ⟨d.symm.trans u,k.symm.trans v⟩



def pairBalances (r : Frame) (b : Bond) (accepted : Bool) : Option (Nat × Nat) :=
  if internal r b && decide (r.proposal.what.units ≤ b.units) then
    let n := if accepted then r.proposal.what.units else 0
    some (r.principal.units-n,b.units-n)
  else none

theorem pair_iff (r : Frame) (b : Bond) (received : Bool) (main own : Nat) :
    pairBalances r b received = some (main,own) ↔
    Triangle r b ∧ r.proposal.what.units ≤ b.units ∧
      main + (if received then r.proposal.what.units else 0) = r.principal.units ∧
      own + (if received then r.proposal.what.units else 0) = b.units := by
  unfold pairBalances
  split
  · next h =>
    simp only [Bool.and_eq_true,triangle_iff,decide_eq_true_eq] at h
    have he := h.1.2.1.2
    simp [h.1,h.2]
    cases received <;> simp <;> omega
  · next h =>
    simp only [Bool.and_eq_true,triangle_iff,decide_eq_true_eq] at h
    exact ⟨(fun e => by cases e),fun ⟨a,b,_⟩ => False.elim (h ⟨a,b⟩)⟩

def forDebtor (obj : Object) (p day n : Nat) : Frame :=
  ⟨⟨7,17,5,.agreement,10,20,.doAct,obj,100⟩,
   ⟨8,17,⟨day,1⟩,⟨7,p,20,obj,n⟩⟩,[],[]⟩

def instruction (byAgreement agreed : Bool) : Item Order :=
  ⟨6,17,⟨4,2⟩,⟨10,30,20,7,18,9,byAgreement,agreed⟩⟩

def factory : Frame :=
  {forDebtor (.thing 6) 30 5 100 with directions:=[instruction true false]}
def supplier : Bond := ⟨9,18,4,.agreement,30,10,.doAct,.thing 6,100⟩
def buyer := {supplier with object:=.money 1}
def bank (ok : Bool) : Frame :=
  {forDebtor (.money 1) 30 5 100 with directions:=[instruction false ok]}
def staff : Employment := ⟨30,10,7,17,true,⟨0,0⟩,none⟩

theorem employees :
    factory.remote = true ∧ ({factory with jobs:=[staff]} : Frame).remote = false ∧
    ({factory with jobs:=[{staff with onDuty:=false}]} : Frame).remote = true ∧
    attributed [staff] factory.principal factory.proposal true = true ∧
    attributed [staff] factory.principal factory.proposal false = false ∧
    attributed [] factory.principal factory.proposal true = false := by decide

theorem delivery_order :
    pairBalances factory supplier false = some (100,100) ∧
    pairBalances factory supplier true = some (0,0) ∧
    factory.principal.answer.against = 10 ∧ supplier.answer.against = 30 ∧
    pairBalances factory {supplier with deal:=19} true = none ∧
    pairBalances factory {supplier with key:=10001} true = none ∧
    pairBalances (bank false) buyer true = none ∧
    pairBalances (bank true) buyer false = some (100,100) ∧
    pairBalances (bank true) buyer true = some (0,0) ∧
    pairBalances (bank true) supplier true = none := by decide

theorem competingOrders :
    let a := instruction true false
    let k := {a with uid:=7,time:=⟨4,3⟩}
    let z := {k with what:={k.what with internalKey:=10}}
    let r := {factory with directions:=[a,z]}
    pairBalances r supplier true=none ∧ pairBalances r {supplier with key:=10} true=none ∧
    pairBalances {factory with directions:=[a,k]} supplier true=some (0,0) ∧
    pairBalances {factory with directions:=[a,a]} supplier true=none ∧
    pairBalances {factory with directions:=[a,{k with uid:=8}]} supplier true=none ∧
    pairBalances {factory with directions:=[a,{k with time:=⟨5,1⟩}]} supplier true=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Actor
