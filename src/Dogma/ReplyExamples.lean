import Dogma.SecondaryReply
set_option autoImplicit false
namespace Dogma.Secondary.Trials

def debt (n : Nat) : Bond := ⟨7,17,1,.agreement,2,1,.doAct,.money 1,n⟩
def basic (n := 100) : Relation := ⟨debt n,3,n,⟨1,0⟩,.contract,true⟩
def due : Moment := ⟨1,1⟩
def last : Moment := ⟨5,9⟩
def cut : Moment := ⟨6,5⟩
def call : Call := ⟨3,17,⟨2,1⟩,⟨2,1,7,100,some last⟩⟩
def reply (n : Nat) (k : Option Moment) (day := 4) : Answer :=
  ⟨5,17,⟨day,1⟩,⟨3,2,1,n,k⟩⟩
def atCut (w : Clock) (r : Option Answer) (c := call) (t := cut) :=
  prelim .citation w (basic 100) due t (some ⟨c,r⟩)

def possible (e : Evidence) :=
  e.options.map (fun b => atCut .receipt (some (reply 0 (if b then some last else some cut))))

theorem reason :
    regime .summary 3 .regulation = none ∧ regime .citation 3 .regulation = some .subsidiary ∧
    regime .summary 3 .clause = none ∧ regime .citation 3 .clause = some .subsidiary ∧
    regime .summary 3 .statute = some .subsidiary ∧ regime .citation 3 .contract = some .subsidiary ∧
    regime .citation 3 (.security false) = some .joint ∧
    regime .citation 3 (.security true) = some .subsidiary ∧
    regime .citation 3 (.company [3,4] 100 99) = some .subsidiary ∧
    regime .citation 4 (.company [3,4] 100 99) = some .subsidiary ∧
    regime .citation 3 (.company [3,4] 100 100) = none ∧
    regime .citation 5 (.company [3,4] 100 99) = none ∧ regime .citation 3 .benefit = none ∧
    additional .citation (basic 100) 1 3 cut = true ∧ main (basic 100) 1 3 = false ∧
    prelim .citation .receipt (basic 100) due cut none = some 0 := by decide

theorem waiting :
    atCut .receipt (some (reply 0 (some ⟨6,1⟩))) = some 100 ∧
    atCut .dispatch (some (reply 0 (some ⟨6,1⟩))) = some 0 ∧
    atCut .receipt (some (reply 0 (some last))) = some 0 ∧
    atCut .receipt none call last = some 0 ∧ atCut .receipt none call ⟨5,10⟩ = some 100 ∧
    atCut .receipt (some (reply 80 (some last))) = some 80 ∧
    atCut .receipt (some (reply 80 (some last))) call last = some 0 ∧
    atCut .receipt (some (reply 80 (some ⟨4,2⟩))) call ⟨4,3⟩ = some 80 ∧
    atCut .receipt (some (reply 100 none)) call last = some 0 ∧
    atCut .receipt none {call with what:={call.what with deadline:=none}} = some 0 ∧
    possible .unknown = [some 100,some 0] ∧ possible .conflict = [] := by decide

theorem controls :
    atCut .receipt none call call.time = none ∧
    atCut .receipt none {call with what:={call.what with debtor:=3}} = none ∧
    atCut .receipt none {call with what:={call.what with key:=8}} = none ∧
    atCut .receipt (some (reply 101 (some last))) = none ∧
    atCut .receipt (some (reply 80 (some ⟨4,0⟩))) = none ∧
    atCut .receipt (some {reply 80 (some last) with uid:=3}) = none ∧
    atCut .receipt (some {reply 80 (some last) with what:=⟨4,2,1,80,some last⟩}) = none ∧
    atCut .receipt (some {reply 80 (some last) with what:=⟨3,2,9,80,some last⟩}) = none := by decide

end Dogma.Secondary.Trials
