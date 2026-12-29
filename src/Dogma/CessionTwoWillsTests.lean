import Dogma.CessionTwoWills
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6100000
namespace Dogma.Cession.Holder.Document.Trial
open Holder.Test
def date : Moment := ⟨6,1⟩
def seen : Moment := ⟨6,3⟩
def offer (n := 42) : Draft :=
  ⟨(action lot.acquired 60).move,5,lot.acquired,bargain lot.acquired n⟩
def x := offer 42
def signature (x : Draft) (a : Actor) : Proof :=
  ⟨x,a,agent x.m a,addressee x.m a,true,date,seen,.yes⟩
def g := signature x .assignor
def h := signature x .assignee
def decline := {h with stance:=.no}
def post (ps : List Proof) (f : Votes.Facts := {}) (u := x) :=
  (transfer xs u seen ps f).map Prod.snd

theorem proof :
    both x date [g,h]=.unknown ∧ both x seen [g]=.unknown ∧
    both x seen [g,{h with person:=2}]=.unknown ∧ both x seen [g,decline]=.no ∧
    both x seen [g,h,decline]=.conflict ∧ both x seen [g,h,h]=.yes ∧
    both x seen [g,{h with toParty:=3}]=.unknown ∧
    both x seen [g,{h with empowered:=false}]=.unknown ∧
    both x seen [g,{h with made:=⟨6,2⟩}]=.unknown ∧
    both x seen [g,signature {x with m:={x.m with key:=8}} .assignee]=.unknown ∧
    both x seen [g,signature {x with rev:=6} .assignee]=.unknown ∧
    both x seen [g,signature (offer 70) .assignee]=.unknown := by
  repeat' first | apply And.intro | rfl

def expensive := offer 70
theorem sameRight :
    post [g,h]=some second ∧
    post [signature expensive .assignor,signature expensive .assignee] {} expensive=some second ∧
    post [g]=none ∧ post [h]=none ∧ post [g,{h with person:=2}]=none ∧
    post [g,h,decline]=none ∧ post [g,signature expensive .assignee]=none ∧
    post [g,h] {essential:=true}=none ∧ post [g,h] {ban:=true}=none ∧
    (post [g,h]).map (fun ys => ys.map Bond.answer)=
      some [⟨3,2,.doAct,.money 1,40⟩,⟨8,2,.doAct,.money 1,60⟩] ∧
    x.exchange.price.answer=⟨6,8,.doAct,.money 1,42⟩ ∧
    x.exchange.title.answer=⟨8,6,.doAct,.right 7,60⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Holder.Document.Trial
