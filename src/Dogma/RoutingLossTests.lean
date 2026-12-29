import Dogma.RoutingLossDirect


set_option autoImplicit false
namespace Dogma.RoutingLoss.Tests
open Recipient Redress Verification Verification.Request
open Redress.WrongPay (Story confirmed)

def send (id a b n : Nat) (t : Moment) : Pay := ⟨id,3,t,⟨71,a,b,.money 1,n⟩⟩
def pass := send 72 99 98 100 ⟨4,2⟩
def part := send 73 98 20 39 ⟨4,3⟩
def rest (t : Moment) := send 74 98 20 61 t
def story (ys : List Pay) : Story := {confirmed with later:=ys}
def short := story [pass,part]
def finish (t : Moment) := story [pass,part,rest t]
def deadline : Moment := ⟨5,0⟩
def review : Moment := ⟨6,0⟩



def same : Origin := fun _ => some (paid 99)

def view (s : Story) (t : Moment := review) (o : Origin := same) :=
  (evaluate o .author {} s [] t).map fun z =>
    (z.1.account.openAmount,z.1.claim.map Demand.quantity,z.2.map Bond.units)

def nine : Bond := ⟨77,3,7,.derived 7,10,20,.doAct,.money 1,9⟩
def demand : Demand := ⟨20,10,.doAct,.money 1,61⟩
def expected : Answer := (⟨true,false,false,true,⟨39,61,0⟩,some demand⟩,some nine)



theorem twoTransfers :
    evaluate same .author {} short [] review=some expected ∧
    Permitted same .author {} short [] review expected ∧
    principal same .author short review=some demand ∧
    claim same .author short review=some nine ∧
    Cut.atDate short review=some (100,some 100,some 9) := by
  have h : evaluate same .author {} short [] review=some expected := rfl
  exact ⟨h,(evaluate_iff ..).mp h,rfl,rfl,rfl⟩

theorem timing :
    view short ⟨4,2⟩=some (100,some 100,none) ∧
    view short ⟨4,3⟩=some (61,some 61,none) ∧
    view short deadline=some (61,some 61,none) ∧
    view short ⟨5,9⟩=some (61,some 61,none) ∧
    view short=some (61,some 61,some 9) ∧
    view (finish ⟨4,4⟩)=some (0,none,none) ∧
    view (finish deadline)=some (0,none,none) ∧
    view (finish ⟨5,1⟩) deadline=some (61,some 61,none) ∧
    view (finish ⟨5,1⟩)=some (0,none,some 9) ∧
    view (finish ⟨7,0⟩)=some (61,some 61,some 9) ∧
    view (finish ⟨7,0⟩) ⟨7,0⟩=some (0,none,some 9) := by
  repeat' first | apply And.intro | rfl

def harm (l : Loss) := {short with harm:=l}
def otherDebt := {short with fault:={short.fault with
  breach:={short.fault.breach with debt:={debt with source:=71}}}}

theorem causeAndTime :
    view (harm {short.harm with linked:=false})=some (61,some 61,none) ∧
    view (harm {short.harm with atTime:=⟨4,9⟩})=some (61,some 61,none) ∧
    view (harm {short.harm with atTime:=deadline})=some (61,some 61,some 9) ∧
    view (harm {short.harm with atTime:=⟨6,1⟩})=some (61,some 61,none) ∧
    view (harm {short.harm with obligation:=71})=some (61,some 61,none) ∧
    view (harm {short.harm with victim:=98})=some (61,some 61,none) ∧
    view (harm {short.harm with id:=7})=some (61,some 61,none) ∧
    view otherDebt=some (61,some 61,none) ∧
    view {short with fault:=(WrongPay.sent .forged Fault.Trials.yes).fault}=
      some (61,some 61,none) ∧
    view {short with fault:={short.fault with grade:=none}}=some (61,some 61,none) ∧
    view {short with receiver:={short.receiver with careful:=false}}=view short := by
  repeat' first | apply And.intro | rfl

def mark (id : Key) (other : Option Pay) : Origin :=
  fun y => if y.uid=id then other else same y

theorem sourceSwitch :
    view short review (mark 73 none)=some (100,some 100,some 9) ∧
    view short review (mark 73 (some {paid 99 with uid:=81}))=some (100,some 100,some 9) ∧
    view short review (mark 73 (some (paid 97)))=some (100,some 100,some 9) ∧
    view short review (mark 72 none)=none ∧
    view (story [pass,{part with what:={part.what with forKey:=7}}])=some (100,some 100,some 9) ∧
    view (story [pass,{part with what:={part.what with object:=.money 2}}])=some (100,some 100,some 9) ∧
    view (story [pass,{part with deal:=4}])=some (100,some 100,some 9) ∧
    view (story [pass,{part with what:={part.what with giver:=97}}])=none := by
  repeat' first | apply And.intro | rfl

def queried (s : Story) (xs : List (Item Ask)) :=
  (evaluate same .author {} s xs review).map fun z =>
    (z.1.bearsRisk,undelivered s.payment z.1.account,z.1.account.openAmount,z.2.map Bond.units)

def small : Story := {short with
  payment:={paid 99 with what:={(paid 99).what with units:=39}},
  later:=[{pass with what:={pass.what with units:=39}},part]}

theorem distinctions :
    queried short []=some (true,61,61,some 9) ∧
    queried short [Request.Tests.asks]=some (false,61,61,some 9) ∧
    queried (finish deadline) []=some (true,0,0,none) ∧
    queried (finish ⟨5,1⟩) []=some (true,0,0,some 9) ∧
    ((evaluate (fun _ => some small.payment) .author {} small [] review).map fun z =>
      (undelivered small.payment z.1.account,z.1.account.openAmount))=some (0,61) ∧
    view {short with receiver:=agency 99 .valid}=some (0,none,none) ∧
    view {short with receiver:=agency 98 .valid}=none ∧
    view {short with receiver:=agency 98 .valid} review (mark 73 none)=some (0,none,none) ∧
    view {short with receiver:=agency 98 (.revoked false false true)}=view short := by
  repeat' first | apply And.intro | rfl



def refund := send 74 98 99 21 ⟨4,4⟩
def branch := send 75 99 97 21 ⟨4,5⟩
def left (n : Nat) := send 76 98 20 n ⟨4,6⟩
def right (id n : Nat) := send id 97 20 n ⟨4,7⟩
def fork (n id k : Nat) := story [pass,part,refund,branch,left n,right id k]
def holdings (s : Story) (t : Moment) :=
  (run same s.receiver s.payment t (before t s.later) (start s.payment)).map fun r =>
    (held 99 r.cash,held 98 r.cash,held 97 r.cash,r.reached,mass r.cash)

theorem returnAndFork :
    holdings (fork 40 80 21) ⟨4,4⟩=some (21,40,0,39,61) ∧
    holdings (fork 40 80 21) ⟨4,5⟩=some (0,40,21,39,61) ∧
    holdings (fork 40 80 21) ⟨4,7⟩=some (0,0,0,100,0) ∧
    view (fork 40 80 21)=some (0,none,none) ∧
    view (fork 40 80 20)=some (1,some 1,some 9) ∧
    view (fork 41 80 20)=none ∧
    view (fork 39 80 22)=none ∧
    view (story [pass,part,refund,send 75 99 98 21 ⟨4,5⟩,left 61])=some (0,none,none) ∧
    view (story [pass,part,refund,send 75 99 98 22 ⟨4,5⟩,left 61])=none ∧
    view (story [pass,part,send 74 98 10 61 ⟨4,4⟩])=some (61,some 61,some 9) := by
  repeat' first | apply And.intro | rfl



theorem attacks :
    view (fork 40 76 21) ⟨4,6⟩=some (21,some 21,none) ∧
    view (fork 40 76 21) ⟨4,7⟩=none ∧
    view (fork 40 71 21)=none ∧
    view (story [pass,pass])=none ∧
    view (story [pass,{part with time:=pass.time}])=none ∧
    view (story [part,pass])=none ∧
    view (story [{part with time:=⟨4,2⟩},{pass with time:=⟨4,3⟩}])=none ∧
    view (story [pass,part,send 74 20 98 1 ⟨4,4⟩])=none ∧
    view (story [pass,part,send 74 99 20 1 ⟨4,4⟩])=none ∧
    view (story [pass,part,send 74 98 98 61 ⟨4,4⟩])=view short ∧
    view (story [pass,part,send 74 98 20 62 ⟨7,0⟩])=view short ∧
    view (story [pass,part,send 74 98 20 62 ⟨7,0⟩]) ⟨7,0⟩=none ∧
    queried short [{Request.Tests.asks with uid:=73}]=none ∧
    view Cut.coincident=none := by
  repeat' first | apply And.intro | rfl

theorem legacyCases :
    view confirmed ⟨6,2⟩=some (70,some 70,some 9) ∧
    view confirmed ⟨8,2⟩=some (0,none,some 9) ∧
    view (Cut.later 74 8 2) ⟨6,2⟩=some (37,some 37,some 9) ∧
    view (Cut.later 74 8 2) ⟨8,2⟩=none ∧
    view (Cut.later 75 5 0)=some (0,none,none) ∧
    view (Cut.later 75 5 1)=some (0,none,some 9) ∧
    view (Recipient.Relay.story .valid Relay.splitPay)=some (0,none,none) ∧
    view (Recipient.Relay.story .forged Relay.splitPay)=some (30,some 30,some 9) := by
  repeat' first | apply And.intro | rfl



def pieces (t : Moment) := story
  [{pass with what:={pass.what with units:=39}},part,send 75 99 98 61 ⟨4,4⟩,rest t]

def earlierDue (s : Story) :=
  {s with fault:={s.fault with breach:={s.fault.breach with event:=⟨4,3⟩}}}

theorem twoPortions :
    view (pieces ⟨4,5⟩)=some (0,none,none) ∧
    view (pieces deadline)=some (0,none,none) ∧
    view (pieces ⟨5,1⟩)=some (0,none,some 9) ∧
    view (pieces ⟨5,1⟩) deadline=some (61,some 61,none) ∧
    view (earlierDue (pieces ⟨4,5⟩))=some (0,none,some 9) ∧
    view (pieces ⟨4,5⟩) review (mark 74 none)=some (61,some 61,some 9) ∧
    view (pieces ⟨4,5⟩) review (mark 75 none)=none ∧
    view {pieces ⟨5,1⟩ with harm:={short.harm with linked:=false}}=some (0,none,none) := by
  repeat' first | apply And.intro | rfl

def over : Story := {short with
  payment:={paid 99 with what:={(paid 99).what with units:=110}}
  later:=[send 72 99 98 110 ⟨4,2⟩,send 73 98 20 107 ⟨4,3⟩]}

theorem excessAndReuse :
    ((evaluate (fun _ => some over.payment) .author {} over [] review).map fun z =>
      (z.1.account,undelivered over.payment z.1.account,z.2))=some (⟨100,0,7⟩,3,none) ∧
    view (story [pass,part,send 74 98 10 61 ⟨4,4⟩,send 75 10 20 61 ⟨4,5⟩])=some (0,none,none) ∧
    view (story [pass,part,send 74 98 10 61 ⟨4,4⟩,send 75 10 20 62 ⟨4,5⟩])=none := by
  repeat' first | apply And.intro | rfl

end Dogma.RoutingLoss.Tests
