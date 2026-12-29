import Dogma.ParticularConduct
import Dogma.Substitute
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.One.History
open Priority




def termsOf (a : Item Pact) : Substitute.Terms :=
  let c := a.what.accord
  ⟨a.uid,a.what.receipt,a.what.second,a.what.first,a.time,c.given,.substitute,
    c.exchange,c.size,false⟩

def asEpisode (a : Item Pact) (y : Item Delivery) : Substitute.Episode :=
  ⟨termsOf a,a.uid,y,true,none⟩

theorem connected_iff (x a y t) :
    connected x a y t=true ↔
      x.uid≠a.uid ∧ a.uid≠y.uid ∧ x.uid≠y.uid ∧ a.deal=x.deal ∧
      a.what.receipt=x.uid ∧ a.what.first=x.what.giver ∧ a.what.second=x.what.recipient ∧
      x.time.earlier a.time=true ∧ a.time.through y.time=true ∧ y.time.through t=true := by
  simp [connected,and_assoc]

theorem special {x a y t} (ok : connected x a y t=true)
    (proper : x.what.giver ≠ x.what.recipient) (n : 0<x.what.units) (q : Inquiry) :
    Replaced (Gain.restore x) q a.what.accord (some y) ↔
      mayAgree q a.what.accord=true ∧
      Substitute.ends (Gain.restore x) (asEpisode a y) t=true := by
  obtain ⟨_,_,id,_,receipt,first,second,_,after,byCut⟩ := (connected_iff ..).mp ok
  have period : a.time.through t=true := by
    simp only [Moment.through_iff] at after byCut ⊢
    omega
  have inv := Ne.symm proper
  have key := Ne.symm id
  rw [Substitute.by_substitute (Gain.restore x) (asEpisode a y) t rfl]
  simp [Replaced,mayAgree,accesses_iff,Substitute.Mutual,Substitute.Given,asEpisode,termsOf,
    Substitute.Vested,Gain.restore,Qualifies,Owes,receipt,first,second,period,n,
    after,byCut,inv,key,and_assoc]
  intro _ _ _ _
  constructor
  · rintro ⟨v,s,u,l,r,g,d,b⟩
    exact ⟨u,l,r.symm,g.symm,v,d.symm,by omega,s⟩
  rintro ⟨u,l,r,g,v,d,b,s⟩
  exact ⟨v,s,u,l,r.symm,g.symm,d.symm,by omega⟩

theorem common (x a y t q) (proper : x.what.giver ≠ x.what.recipient)
    (n : 0<x.what.units) :
    settle x q a y t=some 0 ↔
    connected x a y t=true ∧ mayAgree q a.what.accord=true ∧
      Substitute.ends (Gain.restore x) (asEpisode a y) t=true := by
  by_cases h : connected x a y t=true
  · simp only [settle,h,if_true,true_and,substitution x q _ _ proper n,special h proper n q]
  simp [settle,h]

end Dogma.One.History
