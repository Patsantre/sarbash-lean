import Dogma.RepairOrder
set_option autoImplicit false
namespace Dogma.Redress.Replacement.Repair.Tests

def c : Default :=
  ⟨⟨{Cases.part with object:=.work 1},.task 1,⟨5,0⟩,[]⟩,⟨1,0⟩,⟨5,1⟩,1,[],none,true⟩
def time (n : Nat) := Moment.mk 6 n
def hire : Job := ⟨10,7,4,3,.task 1,1,.hire 5,time 2,1,80⟩
def own : Job := {hire with way:=.self,amount:=0}
def g : Scale := ⟨4,7,.task 1,1,1,time 2,80⟩
def norm := Rule.text .hiredOnly
def trial (j : Job) (r := norm) (q := c) := consider r q j g (time 5)
def later := {own with start:=time 3}
def alt := {g with latest:=time 1}
def low := {g with highest:=79}

theorem opposite :
    trial hire=true ∧ trial {hire with start:=time 3}=false ∧
    trial {hire with amount:=81}=false ∧ trial {hire with amount:=81} .synopsis=true ∧
    trial {hire with start:=time 3} .synopsis=false ∧
    trial own=true ∧ trial later=true ∧ trial later (.text .both)=false ∧
    trial {own with amount:=80}=false ∧
    answers norm c hire [alt,low] (time 5)=.no ∧
    answers norm c hire [alt,g] (time 5)=.unknown ∧
    answers norm c hire [] (time 5)=.conflict ∧
    answers norm c hire [g] (time 5)=.yes := by
  repeat' first | apply And.intro | rfl

def bar (v : Ground) := {c with q:={c.q with limits:=[v]}}
def absent (v : Ground) :=
  trial hire norm (bar v)=false ∧ trial own norm (bar v)=false

theorem limits :
    absent .statute ∧ absent .act ∧ absent .contract ∧ absent .nature ∧
    trial {hire with way:=.hire 2}=false ∧ trial {hire with way:=.hire 3}=false ∧
    trial {hire with orderedBy:=2}=false ∧ trial {hire with quantity:=2}=false ∧
    trial {hire with source:=6}=false ∧ trial {hire with deal:=5}=false ∧
    trial {hire with start:=c.miss}=false ∧ trial {hire with currency:=2}=false ∧
    trial {hire with item:=.service 1}=false ∧ trial {hire with key:=7}=false ∧
    consider norm c hire {g with item:=.service 1} (time 4)=false ∧
    consider norm c hire g (time 1)=false ∧
    consider norm c hire g (time 2)=true := by
  repeat' first | apply And.intro | rfl

def provided : Item Delivery := ⟨30,4,⟨5,0⟩,⟨7,2,3,.work 1,1⟩⟩
def track (e : Item Delivery) := trial hire norm {c with history:=[e]}
theorem missing :
    track provided=false ∧ track {provided with time:=time 0}=false ∧
    track {provided with time:=time 6}=true ∧
    track {provided with deal:=5}=true ∧
    track {provided with what:={provided.what with recipient:=4}}=true ∧
    trial hire norm {c with closed:=some (time 5)}=false ∧
    trial hire norm {c with complete:=false}=false ∧
    trial hire norm {c with miss:=c.q.due}=false := by
  repeat' first | apply And.intro | rfl

def asset (s u : Subject) :=
  let z := {c with q:={c.q with debt:=Cases.part,agreed:=s}}
  consider norm z {hire with item:=u} {g with item:=s} (time 4)
def titled (k : Title) (made : Bool) :=
  let s := Subject.give 1 k true made
  asset s s

theorem kinds :
    titled .owner true=true ∧ titled .economic true=true ∧
    titled .operational true=true ∧ titled .rent false=true ∧
    titled .loan false=true ∧ titled .owner false=false ∧
    titled .economic false=false ∧
    asset (.give 1 .owner true false) (.give 1 .rent true false)=false ∧
    asset (.give 1 .rent true false) (.give 1 .loan true false)=false ∧
    asset (.give 1 .owner true true) (.give 1 .owner true false)=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Replacement.Repair.Tests
