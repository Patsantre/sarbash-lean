import Dogma.OffsetOtherTests
set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 46500
namespace Dogma.Offset.Register.Audit.Catalog.Trial

def first99 (x : Claim) :=
  let f := thirteen x
  let n := f.d.notice
  {f with d:={f.d with notice:={n with what:={n.what with toParty:=99}}}}
def mate (x : Claim) := act x {b with term:=after} 13 33
def bothDeliveries (x : Claim) (u : Bool) (pre := true) :=
  let s := several (first99 x) (mate x)
  ask (if u then {s with entries:=(papersFor (mate x)).entries} else s)
    ((if pre then [mistake (first99 x)] else []) ++ [received (mate x) 46 2 133])

def fromOther (x : Claim) :=
  let f := thirteen x
  let n := f.d.notice
  {f with d:={f.d with notice:={n with what:={n.what with fromParty:=99}}}}

def receivedTwice (x : Claim) (f : Hearing.File) :=
  let s := several f (mate x)
  ask {s with entries:=(papersFor (mate x)).entries} [received f 45 1,received (mate x) 46 2 133]

def opposition (x : Claim) :=
  let g := {x with b:={x.b with debtor:=99}}
  thirteen g

theorem outsiders :
    bothDeliveries a true=deduct ∧ bothDeliveries a false=deduct ∧
    bothDeliveries a true false=deduct ∧
    bothDeliveries late true=deduct ∧ bothDeliveries late false=deduct ∧
    receivedTwice a (fromOther a)=deduct ∧
    receivedTwice late (fromOther late)=deduct ∧
    before a=.error (.earlyData [45]) ∧
    before late=.error (.earlyData [45]) ∧
    altered a=.error (.paper [(45,.wrongText 132)]) ∧
    addresses {} (opposition a)=false ∧
    addresses {} (first99 a)=false ∧ addresses {} (fromOther a)=false ∧
    addresses {} (thirteen a)=true := by
  repeat' first | apply And.intro | rfl

theorem neverRight (v : Hearing.Policy) (x e t ok) :
    ¬LocalKey.Admission v (toggle (first99 a) x) t ok ∧
    ¬LocalKey.Admission v (toggle (fromOther a) e) t ok := by
  exact ⟨noEarlyData v (first99 a) rfl _ _ _,noEarlyData v (fromOther a) rfl _ _ _⟩
end Dogma.Offset.Register.Audit.Catalog.Trial
