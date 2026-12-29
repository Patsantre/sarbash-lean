import Dogma.IndemnityRate



set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Dogma.Indemnify.Title

theorem voted (f a p w es e z person expected)
    (h : transfer f a p w es e=some z)
    (positive : 0<f.damage.gross) (v : f.terms.risk=.vote person expected) :
    a.actor=person ∧ a.unlawful=.yes ∧ z.acquired.b.debtor=person ∧
    ∃ r, f.ballot=some r ∧ Ballots.Identified w f.terms f.cause r ∧ r.choice.vote≠expected ∧
      r.choice.voter=person ∧
      Ballots.result w f.terms f.cause [f.damage] f.ballot=some f.damage.gross := by
  obtain ⟨k,_,act,_⟩ := (transfer_iff ..).mp h
  obtain ⟨_,u,r,b,i,m,d,q,c⟩ := (fromVote _ _ _ _ _ v positive).mp k
  have eq := act.2.1.trans u
  have id := (sameTransfer _ _ _ _ _ _ _ h).2.2.2.1
  obtain ⟨x,y⟩ := i.2.2.2.2.2.2.2.2
  rw [v] at y
  exact ⟨eq,act.2.2.2.2.2.1,id.trans eq,r,b,i,q,(Risk.vote.inj y).1.symm,
    (Ballots.vote_iff _ _ _ _ _ _ _ _ v positive).mpr ⟨r,b,i,m,d,q,c⟩⟩

namespace Trials
open Indemnify.Trials (vote window day)
open Ballots.Checks (slip)

def corporate (paper : Option Ballots.Record) (who : Person := 6) : File :=
  let a := {vote with rate:=.fixed 100}
  {x with
    terms:=a
    cause:=Indemnify.Trials.event a
    damage:={Indemnify.Trials.loss a 15 100 with unit:=27}
    original:={x.original with b:={x.original.b with debtor:=who}}
    ballot:=paper}

def votedCase (paper : Option Ballots.Record) (who := 6) (wrong := Evidence.yes) :=
  let f := corporate paper who
  trace f {act with actor:=who,cause:=f.cause,unlawful:=wrong} .afterFull [] (fund 10 1 100)

theorem voting :
    gross (corporate (some (slip 1))) window=some 0 ∧
    gross (corporate none) window=none ∧
    gross (corporate (some (slip 0))) window=some 100 ∧
    votedCase (some (slip 1))=none ∧ votedCase none=none ∧
    votedCase (some (slip 0))=some (6,1,100,0) ∧
    votedCase (some (slip 0)) 3=none ∧ votedCase (some (slip 0)) 6 .unknown=none ∧
    votedCase (some {slip 0 with known:=day 31})=none ∧
    votedCase (some {slip 0 with incident:={(slip 0).incident with date:=day 4}})=none ∧
    votedCase (some {slip 0 with choice:=⟨5,1,0⟩})=none := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Indemnify.Title
