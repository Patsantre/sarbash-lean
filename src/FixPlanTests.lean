import FixPlanProof
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace Revision.PlanCheck.Tests
open Life Life.Ledger Mixed



def rules : Model.Rules :=
  { release := .establishedUnlessDeclined, afterRefusal := .residual,
    wording := .contextual, priority := .unresolved, contractualConsent := true,
    reading := Surety.contextual, funds := .ownExpense, offsetBy := .counterparty }

def ev (id : EventId) (f : Fact) (day := 1) : Event := ⟨id,17,day,id,f⟩
def pay (id payer amount : Nat) (dest := 1) (who := 2) :=
  ev id (.paid payer dest who amount)
def sec (n : Nat) := ev 2 (.security 2 n false)
def ready : E.Grounds :=
  {refund := some true, surety := some true, shares := .equal, transfer := .forD 4 false}
def doc (credit : Option Path) (g : E.Grounds) (pos := 0)
    (extra : Option Path := none) : Evidence :=
  {facts := ⟨fun _ => some ⟨1,pos,g⟩, fun _ _ => some ⟨1,80,⟨some 1,some true⟩⟩⟩
   awareness := fun _ => some ⟨1,0,⟨some false,some false⟩⟩
   select := fun _ pool => if pool == .excess then extra else credit}
def input (n : Nat) (events : List Event) (tags : List Model.Recourse)
    (d : Evidence) (day := 1) : Input :=
  ⟨⟨⟨⟨17,1,2,3,4,n,true⟩,day,ev 1 .opened :: events⟩,some day,
    {rules with reimbursements := tags}⟩,d,{}⟩

def tiny (x : Option Bool) : Input :=
  input 1 [sec 1,pay 3 4 1,pay 4 2 1 4] [⟨4,3,.suretyRight⟩]
    (doc (some .suretyRight) {surety := x})

def shares (g : E.Grounds) :=
  input 4 [ev 2 (.agreed .creditorAndIncoming false false),pay 3 3 4,pay 4 2 1 3]
    [⟨4,3,.equalPair⟩] (doc (some .equalPair) g)
def denied := shares {ready with shares := .excluded}

def twoPools :=
  input 4 [sec 4,ev 3 (.agreed .creditorAndIncoming false false),ev 4 (.noticeSent 3 4),
    ev 5 (.coverageDeadline 2 4 1),ev 6 (.noticeReceived 4),ev 7 (.coverageConsent 2 3 3),
    pay 8 3 4 1 3,pay 9 2 1 3,pay 10 4 4 1 3,pay 11 3 1 4 3]
    [⟨9,8,.equalPair⟩,⟨11,10,.repeatRegress⟩] (doc (some .equalPair) {ready with shares := .excluded})

def many (a b : Option Bool) :=
  let d := doc (some .suretyRight) {}
  input 6 [sec 6,pay 3 4 3,pay 4 4 3,pay 5 2 1 4,pay 6 2 2 4,pay 7 2 2 4,pay 8 2 1 4]
    [⟨5,3,.suretyRight⟩,⟨6,4,.suretyRight⟩,⟨7,3,.suretyRight⟩,⟨8,4,.suretyRight⟩]
    {d with facts := {d.facts with
      grounds := fun k => some ⟨1,0,{surety := if k = 3 then a else b}⟩}}

def joint (x : Option Bool) :=
  input 4 [sec 4,pay 3 4 6,pay 4 2 2 4,pay 5 1 1 4]
    [⟨4,3,.suretyRight⟩,⟨5,3,.refund⟩] (doc (some .suretyRight) {ready with surety := x})

def dated (pos day : Nat) : Input :=
  input 2 [sec 2,pay 3 4 2,ev 4 (.paid 2 4 2 1) 2] [⟨4,3,.suretyRight⟩]
    (doc (some .suretyRight) {surety := some true} pos) day

def proposal (q : Option Path) :=
  {tiny (some true) with evidence := doc q {surety := some true}}

def g05 := input 1 [sec 1,pay 3 2 1,pay 4 4 1,pay 5 2 1 4] [⟨5,4,.repeatRegress⟩]
    {doc none {refund := some true} with
      select := fun k pool => if k = 4 ∧ pool = .excess then some .suretyRight else none}

def inspectRun (mode : Mode) (i : Input) (j := 3) (path := Path.suretyRight) :=
  (PlanCheck.run mode i).map fun t =>
    (t.issues, t.answer.review j path, t.answer.principal.book.remaining)

def journalIssues (i : Input) :=
  (PlanCheck.run .journal i).map Report.issues


theorem ff12 :
    inspectRun .journal (tiny none) =
      .ok ([⟨4,3,.suretyRight,1,.unknown⟩],.conditional ⟨3,.suretyRight,4,2,1,1⟩ .unknown,0) ∧
    PlanCheck.run .requirePlan (tiny none) =
      .error (.unsupported [⟨4,3,.suretyRight,1,.unknown⟩]) :=
  ⟨rfl,rfl⟩

theorem ff13 :
    inspectRun .journal (tiny (some false)) =
      .ok ([⟨4,3,.suretyRight,1,.excluded⟩],.conditional ⟨3,.suretyRight,4,2,1,1⟩ .excluded,0) ∧
    PlanCheck.run .requirePlan (tiny (some false)) =
      .error (.unsupported [⟨4,3,.suretyRight,1,.excluded⟩]) :=
  ⟨rfl,rfl⟩

theorem ff14 :
    inspectRun .journal (tiny (some true)) =
      .ok ([],.title ⟨3,.suretyRight,4,2,1,1⟩ .satisfied,0) ∧
    inspectRun .requirePlan (tiny (some true)) =
      .ok ([],.title ⟨3,.suretyRight,4,2,1,1⟩ .satisfied,0) :=
  ⟨rfl,rfl⟩



theorem free (q : Option Path) (neq : q ≠ some .suretyRight) :
    ∃ z, Revision.evaluate (proposal q) = .ok z ∧
      PlanCheck.run .requirePlan (proposal q) = .ok ⟨z,[]⟩ ∧
      (∃ π, Compatible z π ∧ Across (proposal q) z π) ∧ ¬ Preserves z := by
  let flow := Flow.reimbursement 3 .suretyRight 2 (E.reason 3 .suretyRight)
  have trace : (PlanCheck.run .requirePlan (proposal q)).map (fun out =>
      ((out.answer.principal.book.entries.map Line.flow).get? 3,
       out.answer.evidence.select 3 .credited)) = .ok (some flow,q) := rfl
  cases h : PlanCheck.run .requirePlan (proposal q) with
  | error => rw [h] at trace; contradiction
  | ok out =>
    rw [h] at trace
    obtain ⟨present,submitted⟩ := Prod.mk.inj (Except.ok.inj trace)
    obtain ⟨bound,at3⟩ := List.get?_eq_some.mp present
    have row : flow ∈ out.answer.principal.book.entries.map Line.flow :=
      List.mem_iff_get.mpr ⟨⟨3,bound⟩,at3⟩
    obtain ⟨l,mem,hit⟩ := List.mem_map.mp row
    have paid : E.Paid out.answer.principal.book 3 .suretyRight := ⟨l,mem,2,E.reason 3 .suretyRight,hit⟩
    obtain ⟨ok,nil,π,plan⟩ := strict_run.mp h
    refine ⟨out.answer,ok,?_,⟨π,plan,prefixes ok plan⟩,?_⟩
    · cases out
      simp_all only [Report.mk.injEq]
    · rintro ⟨π,p,sel⟩
      exact neq (submitted.symm.trans ((sel 3).symm.trans (p.paid _ _ paid)))

theorem no_choice :
    inspectRun .requirePlan (proposal none) =
      .ok ([],.alternative ⟨3,.suretyRight,4,2,1,1⟩,0) ∧
    inspectRun .requirePlan (proposal (some .equalPair)) =
      .ok ([],.alternative ⟨3,.suretyRight,4,2,1,1⟩,0) :=
  ⟨rfl,rfl⟩

theorem denied_partial :
    inspectRun .journal denied 3 .equalPair =
      .ok ([⟨4,3,.equalPair,1,.excluded⟩],.conditional ⟨3,.equalPair,3,2,2,1⟩ .excluded,0) ∧
    PlanCheck.run .requirePlan denied = .error (.unsupported [⟨4,3,.equalPair,1,.excluded⟩]) ∧
    inspectRun .requirePlan (shares ready) 3 .equalPair =
      .ok ([],.title ⟨3,.equalPair,3,2,2,1⟩ (.payable 1),0) :=
  ⟨rfl,rfl,rfl⟩

theorem other_reasons :
    journalIssues (shares {ready with shares := .own 2}) =
      .ok [⟨4,3,.equalPair,1,.otherTerms⟩] ∧
    journalIssues (shares {ready with priority := some (.incomingRight 4 false)}) =
      .ok [⟨4,3,.equalPair,1,.displaced⟩] := ⟨rfl,rfl⟩



theorem both_present :
    inspectRun .journal twoPools 10 .repeatRegress =
      .ok ([⟨9,8,.equalPair,1,.excluded⟩],.title ⟨10,.repeatRegress,4,3,4,1⟩ (.payable 3),0) ∧
    PlanCheck.run .requirePlan twoPools = .error (.unsupported [⟨9,8,.equalPair,1,.excluded⟩]) :=
  ⟨rfl,rfl⟩


theorem same_source :
    inspectRun .journal (joint (some false)) 3 .refund =
      .ok ([⟨4,3,.suretyRight,2,.excluded⟩],.title ⟨3,.refund,4,1,2,1⟩ (.payable 1),0) ∧
    inspectRun .requirePlan (joint (some true)) =
      .ok ([],.title ⟨3,.suretyRight,4,2,4,2⟩ (.payable 2),0) :=
  ⟨rfl,rfl⟩

def four : List Issue :=
  [⟨5,3,.suretyRight,1,.unknown⟩,⟨6,4,.suretyRight,2,.excluded⟩,
   ⟨7,3,.suretyRight,2,.unknown⟩,⟨8,4,.suretyRight,1,.excluded⟩]

theorem all_payments :
    inspectRun .journal (many none (some false)) =
      .ok (four,.conditional ⟨3,.suretyRight,4,2,3,3⟩ .unknown,0) ∧
    PlanCheck.run .requirePlan (many none (some false)) = .error (.unsupported four) ∧
    inspectRun .journal (many (some true) none) =
      .ok ([⟨6,4,.suretyRight,2,.unknown⟩,⟨8,4,.suretyRight,1,.unknown⟩],
        .title ⟨3,.suretyRight,4,2,3,3⟩ .satisfied,0) ∧
    inspectRun .requirePlan (many (some true) (some true)) 4 =
      .ok ([],.title ⟨4,.suretyRight,4,2,3,3⟩ .satisfied,0) :=
  ⟨rfl,rfl,rfl,rfl⟩



theorem cuts :
    inspectRun .requirePlan (dated 4 1) =
      .ok ([],.conditional ⟨3,.suretyRight,4,2,2,0⟩ .unknown,0) ∧
    inspectRun .journal (dated 4 2) =
      .ok ([⟨4,3,.suretyRight,1,.unknown⟩],.conditional ⟨3,.suretyRight,4,2,2,1⟩ .unknown,0) ∧
    inspectRun .requirePlan (dated 3 2) =
      .ok ([],.title ⟨3,.suretyRight,4,2,2,1⟩ (.payable 1),0) :=
  ⟨rfl,rfl,rfl⟩


theorem ignored :
    (PlanCheck.run .requirePlan g05).map (fun t =>
      (t.issues,(t.answer.explain 4 .repeatRegress).problem,t.answer.review 4 .repeatRegress)) =
      .ok ([],some .incompatible,.title ⟨4,.repeatRegress,4,2,1,1⟩ .satisfied) := rfl

def invalid := input 1 [sec 1,pay 3 2 1,pay 4 4 1,pay 5 2 2 4]
    [⟨5,4,.repeatRegress⟩] (doc none ready)

theorem original_error (m : Mode) :
    PlanCheck.run m invalid = .error (.initial (.recovery 5 (.aboveLimit 1))) := rfl

end Revision.PlanCheck.Tests
