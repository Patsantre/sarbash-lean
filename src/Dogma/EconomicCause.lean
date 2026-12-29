import Dogma.Economic
import Dogma.GainVoice
set_option autoImplicit false
namespace Dogma.Quality.Economic
structure Tender where
  site : List Standard.Rule
  first : Moment
  due : Moment
  event : Event

def check (v : Standard.Reading) (at_ : Moment) (k : Key) (b : Bond) (f : Tender) :=
  at_.earlier f.event.act.time && k != f.event.act.uid &&
    period v ⟨b,f.due,f.site⟩ f.event f.first

theorem corresponds (v u k b f) (h : check v u k b f=true) :
    f.event.act.what.giver=b.debtor ∧ f.event.act.what.recipient=b.creditor ∧
    f.event.act.what.units=b.units ∧ (count ⟨b,f.due,f.site⟩ f.event f.due).openAmount=0 := by
  have q := ((Bool.and_eq_true ..).mp h).2
  obtain ⟨_,⟨w,r,_⟩,_⟩ := (inside ..).mp q
  exact ⟨w.2.2.1.1.symm,w.2.2.1.2.1.symm,r,finish _ _ _ _ q⟩

theorem injury (v e b f) (h : Gain.indemnity e=some b) (j : check v e.time e.uid b f=true) :
    f.event.act.what.giver=e.what.actor ∧ f.event.act.what.recipient=e.what.owner ∧
    f.event.act.what.units=e.what.harm ∧ (count ⟨b,f.due,f.site⟩ f.event f.due).openAmount=0 := by
  obtain ⟨_,_,_,_,rfl⟩ := (Gain.indemnity_iff ..).mp h
  exact corresponds _ _ _ _ _ j

theorem excess (v e b f) (h : Gain.recover e=some b) (j : check v e.time e.uid b f=true) :
    f.event.act.what.giver=e.what.recipient ∧ f.event.act.what.recipient=e.what.sender ∧
    e.what.supported+f.event.act.what.units=e.what.delivered ∧
    (count ⟨b,f.due,f.site⟩ f.event f.due).openAmount=0 := by
  obtain ⟨_,a,g,n⟩ := Gain.Author.excess _ _ h
  obtain ⟨p,q,r,s⟩ := corresponds _ _ _ _ _ j
  exact ⟨p.trans a,q.trans g,by rw [r,n],s⟩

theorem duties (x y xs t) (h : Returns.restored x y xs t=some true) :
    Gain.restitute x.deal true [x,y]=[inverse x,inverse y] := by
  obtain ⟨⟨m,r,s,d,p,q,_⟩,_⟩ := (Returns.exact ..).mp h
  have n : y.what.giver≠y.what.recipient := by rw [←r,←s];exact Ne.symm d
  have a : (x.what.giver != x.what.recipient)=true := (bne_iff_ne ..).mpr d
  have b : (y.what.giver != y.what.recipient)=true := (bne_iff_ne ..).mpr n
  simp [Gain.restitute,List.filter,a,b,p,q,m];exact ⟨rfl,rfl⟩

def tender (i n : Nat) : Tender :=
  ⟨[⟨.term,1⟩],⟨5,1⟩,⟨6,1⟩,⟨⟨i,7,⟨6,0⟩,⟨4,20,10,.money 1,n⟩⟩,1,true⟩⟩
def pay (i n : Nat) :=
  (Gain.recover (Gain.payment 6 5)).map (fun b => check .together ⟨5,1⟩ 4 b (tender i n))
def harm : Item Gain.Damage := ⟨4,7,⟨5,1⟩,⟨8,10,20,true,true,6⟩⟩
def cure (n : Nat) :=
  (Gain.indemnity harm).map (fun b => check .together harm.time harm.uid b (tender 5 n))
theorem cases :
    pay 5 1=some true ∧ pay 4 1=some false ∧ pay 5 6=some false ∧
    cure 5=some false ∧ cure 6=some true := by decide
end Dogma.Quality.Economic
