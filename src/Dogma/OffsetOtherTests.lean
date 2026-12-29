import Dogma.OffsetDueTests
set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 44000
namespace Dogma.Offset.Register.Audit.Catalog.Trial
def thirteen (x : Claim) := act x {b with term:=after} 13
def mistake (f : Hearing.File) : Event := {received f 45 1 with what:=.delivery 132 99}
def routes (f : Hearing.File) := [mistake f,received f 46 2]
def deduct := answered (0,13,30) (0,13,24)
def double (x : Claim) (grant:=true) := ask (papersFor (thirteen x) grant) (routes (thirteen x))
def one (x : Claim) := ask (papersFor (thirteen x)) [received (thirteen x) 46 2]
def before (x : Claim) := ask (papersFor (thirteen x)) [received (thirteen x) 45 1,received (thirteen x) 46 2]
def altered (x : Claim) :=
  let f := thirteen x
  ask {papersFor f with sheets:=fun _ => some (Mandate.expected r)} [mistake f]

theorem receiver :
    one a=deduct ∧ double a=deduct ∧ one late=deduct ∧ double late=deduct ∧
    ask (papersFor (thirteen a)) [mistake (thirteen a)]=no ∧
    before a=.error (.earlyData [45]) ∧ before late=.error (.earlyData [45]) ∧
    double late false=.error (.hearing (.statements [(46,.active)])) ∧
    altered a=.error (.paper [(45,.wrongText 132)]) := by
  repeat' first | apply And.intro | rfl



theorem differentFile :
    ask (papersFor (thirteen late) false) [mistake (thirteen late)] =
      .ok [((false,false),some (some (45,.recorded (.title (serial late.b))),[none,none]))] := by rfl

end Dogma.Offset.Register.Audit.Catalog.Trial
