import Dogma.AmendRetention
set_option autoImplicit false
namespace Dogma.Personal.Amend.Chain.Tests
def ids : Parties := ⟨7,100,0,1,2⟩

def due (lots rate date : Nat) : Terms := ⟨lots*100+lots*rate,date⟩
def f : File := ⟨ids,2,due 1 5 12,{},8,8⟩
def up : Edit := ⟨ids,⟨8,4,due 1 10 12,false,false⟩,[]⟩
def next : Edit := ⟨ids,⟨9,6,due 1 9 12,false,false⟩,[]⟩
def payLater := {up with proposal:=revised false}
def yes (n : Nat) : Approval := ⟨ids,⟨8,n,4⟩,up.proposal.terms,.yes⟩
def check (w : Approval) (k:=8) :=
  (run .whole {f with known:=k} [{up with consents:=[w]},next]).map (fun s => s.2.amount)

theorem parties :
    check (yes 3)=some 109 ∧ check (yes 5)=some 109 ∧
    check (yes 5) 4=some 105 ∧ check {yes 5 with clear:=.unknown}=none ∧
    check {yes 5 with link:={ids with surety:=4}}=none ∧
    check {yes 5 with link:={ids with security:=101}}=none ∧
    check {yes 5 with item:=⟨8,5,9⟩}=some 105 ∧
    check {yes 5 with exact:=due 1 9 12}=none ∧
    run .whole f [up,next]=some (⟨109,12⟩,⟨105,12⟩) ∧
    run .whole f [next,up]=none ∧ run .whole f [up,{next with proposal:={next.proposal with key:=8}}]=none ∧
    contrast (f.first,f.first) up=((⟨110,12⟩,⟨105,12⟩),none) := by
  repeat' first | apply And.intro | rfl

def shifted (v : Scope) (p : Advance) :=
  (run v {f with advance:=p} [payLater]).map Prod.snd
def delay (risk : Bool) :=
  run .whole {f with first:=due 1 0 12} [⟨ids,⟨8,4,due 1 0 24,risk,false⟩,[]⟩]

theorem boundary :
    shifted .whole (bounds 2 (some 110) (some 21))=some ⟨105,12⟩ ∧
    shifted .whole (bounds 2 (some 110) (some 22))=some ⟨110,24⟩ ∧
    shifted .severable (bounds 2 (some 110) (some 21))=some ⟨110,12⟩ ∧
    shifted .severable unbounded=some ⟨105,12⟩ ∧
    delay true=some (⟨100,24⟩,⟨100,12⟩) ∧ delay false=some (⟨100,24⟩,⟨100,24⟩) := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Amend.Chain.Tests
