import Dogma.MixedElectionLaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000



namespace Dogma.MixedElection.Trials
open Alternative

def f : Whole :=
  ⟨orderWork,Transfer.Trials.f.move,20,30,true,true,Transfer.Trials.f.terms,true⟩
def run (xs : List Event) : History := ⟨f,{},cut,xs,[]⟩
def atTime (k : Nat) := {run [] with t := ⟨8,k⟩}
def pickWork := oral 1 10 20 work 8 1
def pickMoney := oral 2 10 30 sum 8 3
def demand := oral 3 30 10 sum 8 4
def d : Power := ⟨10,.defaultDebtor⟩
def k : Power := ⟨30,.debtorLate⟩
def one : Bond := ⟨17,17,17,.agreement,10,30,.doAct,.work 7,1⟩
def hundred : Bond := ⟨17,17,17,.agreement,10,30,.doAct,.money 1,100⟩
def dueWork := some (Finding.bound pickWork d ⟨8,2⟩ (some one))
def dueMoney := some (Finding.bound pickMoney d ⟨8,3⟩ (some hundred))
def lateMoney := some (Finding.bound demand k ⟨8,4⟩ (some hundred))

def give (id pos payee : Nat) (act : Act) (n : Nat) : Event :=
  ⟨id,17,⟨8,pos⟩,⟨17,10,act,.conduct ⟨17,10,payee,act.object,n⟩⟩⟩
def cash := give 5 8 30 sum 100
def job := give 5 8 30 work 1
def silent := give 2 3 30 sum 100
def prior := give 1 1 20 work 1

theorem bothAvailable :
    full f = true ∧
    (atTime 3).may d work = true ∧ (atTime 3).may d sum = true ∧
    (atTime 3).may k work = false ∧ (atTime 4).may k work = true ∧
    (atTime 4).may d sum = false ∧ (atTime 4).may k sum = true ∧
    (atTime 3).may d {sum with units := 1} = false ∧
    (run [pickWork]).review = dueWork ∧ (run [pickMoney]).review = dueMoney ∧
    (run [demand]).review = lateMoney := by
  repeat' first | apply And.intro | rfl

theorem concentration :
    (run [pickWork,pickMoney,demand]).review = dueWork ∧
    (run [pickMoney,demand]).review = dueMoney ∧
    (run [pickWork]).may k sum = false ∧
    (run [pickWork,pickMoney,cash]).review = dueWork ∧
    (run [pickWork,pickMoney,job]).review = some (.bound pickWork d ⟨8,2⟩ none) ∧
    (run [pickMoney,job]).review = dueMoney ∧
    (run [pickMoney,cash]).review = some (.bound pickMoney d ⟨8,3⟩ none) ∧
    (run [demand,job]).review = lateMoney ∧
    (run [demand,cash]).review = some (.bound demand k ⟨8,4⟩ none) := by
  repeat' first | apply And.intro | rfl

theorem conduct :
    (run [prior,demand]).review = some (.satisfiedBefore prior d) ∧
    (run [silent,demand]).review = some (.bound silent d ⟨8,3⟩ none) ∧
    (run [give 2 3 30 work 1]).review = some (.bound (give 2 3 30 work 1) d ⟨8,3⟩ none) ∧
    (run [give 2 3 30 sum 1,demand]).review = lateMoney ∧
    (run [pickMoney,give 5 8 30 sum 99]).review = dueMoney ∧
    (run [pickMoney,give 5 8 30 sum 101]).review = dueMoney ∧
    (run [pickMoney,give 5 8 31 sum 100]).review = dueMoney ∧
    (run [cash]).review = some (.openChoice k) ∧
    (run [give 8 4 30 sum 100,oral 9 30 10 sum 8 5]).review =
      some (.bound (oral 9 30 10 sum 8 5) k ⟨8,5⟩ (some hundred)) := by
  repeat' first | apply And.intro | rfl

def earlierMove := {f with m := {f.m with date := ⟨8,0⟩}}
def closedBefore (a : Act) :=
  {run [pickWork,give 2 2 20 a a.units,demand] with f := {f with m := {f.m with date := ⟨8,3⟩}}}

theorem beforeMove :
    (closedBefore work).review = some (.satisfiedBefore pickWork d) ∧
    (closedBefore sum).review = some (.bound pickWork d ⟨8,3⟩ (some one)) ∧
    {run [pickWork,demand] with f := earlierMove}.review = lateMoney ∧
    (run [pickWork,demand]).review = dueWork := by
  repeat' first | apply And.intro | rfl

def notice (pos : Nat) : Cession.Mail.Letter :=
  ⟨f.m,20,10,30,true,true,⟨8,2⟩,some ⟨8,pos⟩⟩
def mail (xs : List Event) (ns : List Cession.Mail.Letter) := {run xs with notices := ns}
def toOld := give 5 5 20 work 1
def oldMoney := give 2 3 20 sum 100
def oldSpeech := oral 2 10 20 sum 8 3
def laterSpeech := letter 2 10 20 sum ⟨8,3⟩ (some ⟨8,3⟩)

theorem receipt :
    (mail [pickWork,toOld] [notice 4]).review = dueWork ∧
    (mail [pickWork,toOld] [notice 6]).review = some (.bound pickWork d ⟨8,2⟩ none) ∧
    (mail [pickWork,toOld] [notice 5]).gate = .noticeOrder ∧
    (mail [pickWork,toOld] [notice 5,notice 4]).review = dueWork ∧
    (mail [pickWork,toOld] [{notice 4 with fromParty := 30}]).review = dueWork ∧
    (mail [pickWork,toOld] [{notice 4 with addressed := 11}]).review =
      some (.bound pickWork d ⟨8,2⟩ none) ∧
    (mail [pickWork,toOld] [{notice 4 with written := false}]).review =
      some (.bound pickWork d ⟨8,2⟩ none) ∧
    (mail [pickWork,toOld] [{notice 4 with about := {f.m with key := 19}}]).review =
      some (.bound pickWork d ⟨8,2⟩ none) ∧
    (mail [pickWork,toOld] [{notice 4 with sent := ⟨8,6⟩}]).gate = .invalid := by
  repeat' first | apply And.intro | rfl

theorem formerAddress :
    (run [oldMoney,demand]).review = some (.bound oldMoney d ⟨8,3⟩ none) ∧
    (mail [oldMoney,demand] [notice 2]).review = lateMoney ∧
    (mail [oldMoney,demand] [notice 3]).gate = .noticeOrder ∧
    (mail [oldSpeech,demand] [notice 2]).review = lateMoney ∧
    (mail [laterSpeech,demand] [notice 2]).review = lateMoney ∧
    (mail [pickMoney,demand] [notice 2]).review = dueMoney ∧
    (mail [silent,demand] [notice 2]).review = some (.bound silent d ⟨8,3⟩ none) ∧
    (run [oldSpeech,demand]).review = lateMoney := by
  repeat' first | apply And.intro | rfl

def credit : Grant := ⟨.contract,.creditor⟩
def third : Grant := ⟨.law,.outsider 40⟩
def delegate (g : Grant) (xs : List Event) :=
  {run xs with f := {f with c := {f.c with grantTo := some g}}}
def revertToD (g : Grant) : Power := ⟨10,.returned g⟩
def afterDeadline := oral 4 10 30 work 8 5
def allowSpeech (g : Grant) := {delegate g [afterDeadline] with v := {after := .expression}}
def byThird (both : Bool) : Event := ⟨1,17,⟨8,3⟩,⟨17,40,sum,.oral 10 both⟩⟩

theorem returnPower :
    (delegate credit [afterDeadline]).review = some (.openChoice (revertToD credit)) ∧
    (delegate credit [afterDeadline,cash]).review = some (.bound cash (revertToD credit) ⟨8,8⟩ none) ∧
    (allowSpeech credit).review = some (.bound afterDeadline (revertToD credit) ⟨8,5⟩ (some one)) ∧
    (delegate third []).may (revertToD third) sum = true ∧
    (delegate third [cash]).review = some (.bound cash (revertToD third) ⟨8,8⟩ none) ∧
    (allowSpeech third).review = some (.bound afterDeadline (revertToD third) ⟨8,5⟩ (some one)) ∧
    (delegate third [byThird false]).review = some (.openChoice (revertToD third)) ∧
    (delegate third [byThird true,afterDeadline]).review =
      some (.bound (byThird true) ⟨40,.granted third⟩ ⟨8,3⟩ (some hundred)) := by
  repeat' first | apply And.intro | rfl

def wasK := oral 1 20 10 work 8 1
def isK := oral 2 30 10 sum 8 3
def other : Grant := ⟨.otherAct,.creditor⟩

theorem source :
    (delegate credit [wasK,isK]).review =
      some (.bound wasK ⟨20,.granted credit⟩ ⟨8,2⟩ (some one)) ∧
    (delegate credit [isK]).review =
      some (.bound isK ⟨30,.granted credit⟩ ⟨8,3⟩ (some hundred)) ∧
    (delegate credit [oral 2 20 10 sum 8 3]).review = some (.openChoice (revertToD credit)) ∧
    (delegate other [isK]).review =
      some (.bound isK ⟨30,.granted other⟩ ⟨8,3⟩ (some hundred)) ∧
    {delegate other [isK] with v := {reading := .short}}.review = some (.openChoice k) ∧
    (delegate ⟨.contract,.outsider 30⟩ []).gate = .invalid := by
  repeat' first | apply And.intro | rfl

def beforeDeadline (xs : List Event) := {run xs with t := ⟨8,3⟩}
def opposing := oral 3 30 10 work 8 6
def posting (v : Counting) := letter 2 10 30 sum ⟨8,3⟩ (some ⟨8,4⟩) v

theorem clocks :
    (run [posting .reached,opposing]).review =
      some (.bound opposing k ⟨8,6⟩ (some one)) ∧
    {run [posting .sent,opposing] with v := {count := .sent}}.review =
      some (.bound (posting .sent) d ⟨8,3⟩ (some hundred)) ∧
    (run [posting .sent,opposing]).gate = .invalid ∧
    (run [letter 1 10 20 work ⟨8,1⟩ (some ⟨8,3⟩)]).gate = .letterInTransit ∧
    (run [oral 1 10 20 work 8 2]).gate = .orderOpen ∧
    (run [pickMoney,{demand with time := ⟨8,3⟩}]).gate = .invalid ∧
    (run [pickWork,{demand with uid := 1}]).gate = .invalid ∧
    (run [{demand with uid := 12}]).gate = .invalid ∧
    (run [demand,pickWork]).gate = .invalid ∧
    (beforeDeadline [demand]).gate = .invalid := by
  repeat' first | apply And.intro | rfl

def gateFor (z : Whole) := {run [pickWork] with f := z}.gate
def different := {pickWork with what := {pickWork.what with debt := 23}}

theorem identity :
    gateFor {f with m := {f.m with deal := 23}} = .invalid ∧
    gateFor {f with m := {f.m with key := 23}} = .invalid ∧
    gateFor {f with m := {f.m with debtor := 11}} = .invalid ∧
    gateFor {f with m := {f.m with old := 21}} = .invalid ∧
    gateFor {f with toParty := 31} = .invalid ∧
    gateFor {f with fromParty := 21} = .invalid ∧
    gateFor {f with willTake := false} = .invalid ∧
    gateFor {f with willGive := false} = .invalid ∧
    gateFor {f with permitted := false} = .invalid ∧
    gateFor {f with c := {f.c with acts := [work,work]}} = .invalid ∧
    gateFor {f with c := {f.c with acts := [work,{sum with units := 0}]}} = .invalid ∧
    (run [different,demand]).review = lateMoney ∧
    (run [{pickWork with deal := 23},demand]).review = lateMoney ∧
    (run [pickMoney,{cash with deal := 23}]).review = dueMoney ∧
    (run [pickMoney,{cash with what := {cash.what with way := .conduct ⟨23,10,30,.money 1,100⟩}}]).review =
      dueMoney ∧
    (run [pickMoney,{cash with what := {cash.what with way := .conduct ⟨17,10,30,.money 2,100⟩}}]).review =
      dueMoney := by
  repeat' first | apply And.intro | rfl



theorem attack :
    Alternative.result {} (successor f) cut [pickWork,demand] = some (.claim hundred) ∧
    (run [pickWork,demand]).subject [hundred] = false ∧
    (run [pickWork,demand]).subject [one] = true ∧
    (run [pickWork,demand]).subject [one,hundred] = false ∧
    (run [pickWork,demand]).subject [{one with creditor := 20}] = false ∧
    (run [pickMoney]).subject [{hundred with units := 1}] = false ∧
    (run [pickMoney,cash]).subject [hundred] = false ∧
    (run [silent]).subject [hundred] = false ∧
    (run []).subject [one] = false := by
  repeat' first | apply And.intro | rfl

def even := {f with c := Old.equal.c}
def straight : History := {run [pickWork] with f := even}


theorem witnesses :
    (run []).Ready ∧ (run [pickWork,demand]).Ready ∧
    (mail [oldMoney,demand] [notice 2]).Ready ∧
    (delegate third [cash]).Ready ∧ straight.Ready ∧ straight.OrdinaryAddress ∧
    (run [pickWork]).Fits 1 ∧ ¬ (run []).Fits 1 := by
  refine ⟨(History.gate_iff _).mp rfl,(History.gate_iff _).mp rfl,
    (History.gate_iff _).mp rfl,(History.gate_iff _).mp rfl,
    (History.gate_iff _).mp rfl,?_,?_,?_⟩
  · intro y i
    have e : y = pickWork := by change y ∈ [pickWork] at i; simpa using i
    subst y
    exact fun g => Bool.false_ne_true ((straight.former_iff pickWork).mpr g)
  · have ok : (run [pickWork]).OrdinaryAddress := by
      intro y i
      have e : y = pickWork := by change y ∈ [pickWork] at i; simpa using i
      subst y
      exact fun g => Bool.false_ne_true (((run [pickWork]).former_iff pickWork).mpr g)
    exact (((run [pickWork]).common 1 ((History.gate_iff _).mp rfl) ok).1).mp rfl
  · intro fit
    have e : sum.units = 1 := fit.1 (((run []).unchosen).mp rfl) _ (by
      change sum ∈ [work,sum]; simp)
    exact (by decide : sum.units ≠ 1) e

theorem oldAgain :
    Transfer.review {} Old.equal cut [pickWork] = straight.review.map Finding.forOld := by
  have r := witnesses.2.2.2.2
  apply straight.uniform 1 r.1 r.2.1
  intro a i
  change a ∈ [work,{sum with units := 1}] at i
  simp at i
  rcases i with rfl|rfl <;> rfl

theorem continued :
    (run [pickWork,demand,job]).review = some (.bound pickWork d ⟨8,2⟩ none) := by
  have g : (beforeDeadline [pickWork]).review = dueWork := rfl
  exact (beforeDeadline [pickWork]).noSecond pickWork d ⟨8,2⟩ (some one) g cut rfl
    [demand,job] (by intro y i; simp at i; rcases i with rfl|rfl <;> rfl)
    ((History.gate_iff _).mp rfl)

def laterMove (xs : List Event) :=
  {run xs with f := {f with m := {f.m with date := ⟨8,5⟩}}}
def select20 := oral 1 20 10 work 8 4
def select30 := oral 2 30 10 sum 8 6

theorem expiredBeforeMove :
    (laterMove [select20,select30]).review =
      some (.bound select20 ⟨20,.debtorLate⟩ ⟨8,5⟩ (some one)) ∧
    (laterMove [select30]).review = some (.bound select30 k ⟨8,6⟩ (some hundred)) ∧
    (laterMove []).may k sum = true ∧
    (laterMove [oral 1 10 20 work 8 4,select30]).review =
      some (.bound select30 k ⟨8,6⟩ (some hundred)) := by
  repeat' first | apply And.intro | rfl

def ledger (ns : List Cession.Mail.Letter) :=
  let h := mail [oldMoney] ns
  let z := file h.f 100
  (Cession.Mail.Fiction.onOld (Transfer.original z sum) h.m (Transfer.source z).cause
    h.f.permitted h.box (delivery oldMoney ⟨17,10,20,.money 1,100⟩)).map
    (fun e => (e.credited,e.balance,e.actualHolder,e.event.what.recipient))

theorem compareReceipts :
    ledger [] = some (100,0,30,20) ∧ ledger [notice 2] = some (0,100,30,20) ∧
    ledger [notice 3] = none ∧ ledger [notice 4] = some (100,0,30,20) ∧
    (mail [oldMoney] [notice 2]).review = some (.openChoice k) ∧
    (mail [oldMoney] [notice 4]).review = some (.bound oldMoney d ⟨8,3⟩ none) := by
  repeat' first | apply And.intro | rfl

open Transfer.Trials (early change)
def originalCase (xs : List Event) := {run xs with f := {f with c := bake}}

theorem sevenEight :
    (originalCase [early,change]).subject [owes (successor f) (cookies 7)] = true ∧
    (originalCase [early,change]).subject [owes (successor f) (cookies 8)] = false ∧
    (originalCase [change]).subject [owes (successor f) (cookies 8)] = true ∧
    (originalCase [early,change]).review.map Finding.forOld =
      Transfer.Trials.evaluate [early,change] ∧
    (originalCase [change]).review.map Finding.forOld = Transfer.Trials.evaluate [change] := by
  repeat' first | apply And.intro | rfl

end Dogma.MixedElection.Trials
