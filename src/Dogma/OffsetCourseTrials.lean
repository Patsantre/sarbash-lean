import Dogma.OffsetCourse
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000
namespace Dogma.Offset.Register.Audit

def legacyProblem : Issue → Problem
  | .recorded h => h
  | _ => .unresolved

def back (v : Roll) : Except Failure Result :=
  match v.failure with
  | none => .ok (actions v.lines,v.ledger)
  | some (i,h) => .error (.atEntry i (legacyProblem h))

theorem priorSteps (r p s es) : back (advance .filed r p s es)=walk r p s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases k : decideRow r p s e with
    | error h => simp [advance,walk,row,attached,k,back,legacyProblem]
    | ok d =>
      simp only [advance,walk,row,attached,k]
      rw [←ih]
      cases v : advance .filed r p (apply s d) es with
      | mk z ls f =>
        cases f with
        | none => rfl
        | some i => rfl

theorem backwards (r p es t) :
    ((explainAll .filed r p es t).map back).getD (.error .order)=answer r p es t := by
  cases h : Trace.ordered (through es t) <;> simp [explainAll,answer,h,priorSteps]

namespace Trial
open Tests

def summary (r : Registry) (p : Policy) (xs : List Event) (m : Copies := .filed)
    (t : Moment := ⟨4,0⟩) :=
  (explainAll m r p xs t).map fun z =>
    (z.lines,z.ledger.offset 10,z.ledger.money 10,z.ledger.seen 32,z.failure)

def first := Line.mk 41 newWord none

def fileWith (n : Nat) (forbid := false) : Registry :=
  let f := {effective 32 10 20 n with prohibited:=forbid}
  {source with acts:=fun i => if i=32 then some f else application i
               copies:=fun i => if i=132 then some ⟨32,f.d.notice.what⟩ else documents i}

def why (n : Nat) (lock := false) (p : Policy := {}) :=
  (summary (fileWith n lock) p [x,q]).map fun s =>
    (s.1.map Line.because,s.2.1,s.2.2.2.1,s.2.2.2.2)
def reasonOf (w : Refusal) := some ([none,some w],3,true,(none : Option (Key × Issue)))

theorem distinguishes :
    why 3 true=reasonOf .ineligible ∧
    why 3 false {volume:=.exact}=reasonOf .excess ∧
    why 0=reasonOf .zero ∧
    why 1 false {volume:=.partialOpen}=some ([],0,false,some (41,.recorded .unresolved)) ∧
    summary (fileWith 1) {volume:=.partialOpen} [payment 10 2,q]=
      some ([⟨41,.paid 10 2,none⟩],0,2,false,some (42,.recorded .unresolved)) ∧
    summary source {} [receipt 41 135 2 1,q]=
      some ([⟨41,.net 35 10 20 5,none⟩,⟨42,.stop 32,some .exhausted⟩],5,0,true,none) := by
  repeat' first | apply And.intro | rfl

def sample (copy : Option Original) :=
  Copies.compared (fun k => if k=131 then some (version (effective 31 10 20)) else copy)
def stated := version (effective 32 10 20)
def sent (copy : Option Original) := summary source {} [x,q] (sample copy)
def trouble (i : Issue) := some ([first],3,0,false,some (42,i))

theorem comparePapers :
    sent (some stated)=some ([first,⟨42,.net 32 10 20 2,none⟩],5,0,true,none) ∧
    sent none=trouble (.absent 132) ∧
    sent (some {stated with sent:=⟨1,1⟩})=trouble (.wrongTime 132) ∧
    sent (some {stated with route:=.substitute (grant true)})=trouble (.wrongRoute 132) ∧
    sent (some {stated with route:=.assignment 4 ⟨1,0⟩ true})=trouble (.wrongRoute 132) ∧
    sent (some {stated with deal:=18})=trouble (.wrongText 132) ∧
    sent (some {stated with text:={stated.text with amount:=2}})=trouble (.wrongText 132) := by
  repeat' first | apply And.intro | rfl

theorem keepsFirst :
    summary source {} [x,defect]=trouble (.recorded (.altered 130)) ∧
    summary source {} [payment 10 4,defect]=
      some ([⟨41,.paid 10 4,none⟩],0,4,false,some (42,.recorded (.altered 130))) ∧
    summary source {} [x,defect] .filed ⟨3,0⟩=some ([first],3,0,false,none) ∧
    summary source {} [x,defect] .filed ⟨3,1⟩=trouble (.recorded (.altered 130)) ∧
    summary source {} [x,x]=none ∧ summary source {} [q,x]=none := by
  repeat' first | apply And.intro | rfl

end Trial
end Dogma.Offset.Register.Audit
