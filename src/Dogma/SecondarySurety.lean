import Dogma.PaymentTitle
import Dogma.PostedShare
import Dogma.SecondaryReturn


set_option autoImplicit false
namespace Dogma.Personal.Transfer.SuretyOutcome
open Secondary.Triangle

structure Cover where
  i : Instrument
  original : Bond
  terms : Replacement.Attributes
  enabled : Dogma.Evidence
  full : Dogma.Evidence
  reading : Exceptions.Reading
  rules : List Exceptions.Clause


def fund (c : Cover) (m : Money) (n : Nat) : Fund :=
  let b := c.original
  ⟨c.i,c.enabled==.yes,⟨{b with units:=n},.ordinary,c.terms⟩,
    ⟨c.i.id,b.deal,b.key,b.debtor,b.creditor,c.i.surety,m.time⟩,
    ⟨c.i.id,m,min n m.what.units⟩,0,b⟩

def items (n : Nat) : Volume.Claim := ⟨n,0,0,0,0⟩
def split (m : Money) (n : Nat) : Papers.Parts := ⟨min n m.what.units,0,0,0,0⟩

def standard (c : Cover) := decide (c.i.route=.solidary ∨ c.i.route=.subsidiary)

def post (c : Cover) (m : Money) (n : Nat) (cut : Moment) :=
  if c.full=.yes ∧ n≤c.original.units ∧ c.terms.due.through m.time=true ∧ standard c=true then
    Papers.convey c.reading (fund c m n) (items n) (split m n) c.rules cut
  else none

def Effective (c : Cover) (m : Money) (n : Nat) (cut : Moment) (z : Result) :=
  let f := fund c m n
  c.full=.yes ∧ n≤c.original.units ∧ c.terms.due.through m.time=true ∧ standard c=true ∧
    Papers.bound f (items n) (split m n)=true ∧
    Exceptions.retains c.reading c.i .title c.rules=some true ∧ Law f cut ∧ made f=z

theorem used (c m n cut z) : post c m n cut=some z ↔ Effective c m n cut z := by
  unfold post
  split
  · next j =>
      rw [Papers.convey_iff]
      exact ⟨fun k => ⟨j.1,j.2.1,j.2.2.1,j.2.2.2,k⟩,fun h => h.2.2.2.2⟩
  · next j =>
      exact ⟨fun h => by contradiction,fun h => (j ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩).elim⟩

theorem route {c m n cut z} (h : post c m n cut=some z) :
    ∃ b : Bool,c.i.route=(if b then .subsidiary else .solidary) ∧
      Secondary.Warning.route (.security b) .usual=some (some .assigned) ∧
      Secondary.Warning.route (.security b) .usual≠some (some .recourse) := by
  have j := ((used ..).mp h).2.2.2.1
  simp only [standard,decide_eq_true_eq] at j
  rcases j with k|k
  · exact ⟨false,k,by decide⟩
  · exact ⟨true,k,by decide⟩


theorem adjudged {c m n cut z} (h : post c m n cut=some z) :
    result (fund c m n) cut=some z ∧
    c.enabled=.yes ∧ c.i.covers .principal=true ∧
    (Cession.change (fund c m n).primary (entry (fund c m n)) cut true).map Comparison.effect=some z := by
  obtain ⟨_,_,_,_,b,_,j,t⟩ := (used ..).mp h
  have r := (title ..).mpr ⟨j,t⟩
  have pos : 0<min n m.what.units := j.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1
  have size : min n m.what.units≤Volume.slice (items n) c.i.covers .principal :=
    ((Papers.bound_iff ..).mp b).2.2.2.2.1
  have act : (c.enabled==.yes)=true := j.2.2.1
  refine ⟨r,(beq_iff_eq ..).mp act,?_,((together ..).mp r).2⟩
  cases k : c.i.covers .principal
  · simp [Volume.slice,k] at size;omega
  · rfl

theorem intact {c m n cut z} (h : post c m n cut=some z) :
    z.successor={c.original with creditor:=c.i.surety,units:=min n m.what.units} ∧
    0<z.successor.units ∧ z.held+z.successor.units=n ∧ z.terms=c.terms ∧
    z.date=m.time ∧ z.date.through cut=true ∧
    m.what.giver=c.i.surety ∧ m.what.recipient=c.original.creditor ∧
    m.deal=c.original.deal ∧ m.what.forKey=c.original.key ∧
    (∀ b : Bool,c.i.route=(if b=true then .subsidiary else .solidary) →
      Secondary.Warning.route (.security b) .usual=some (some .assigned) ∧
      Secondary.Warning.route (.security b) .usual≠some (some .recourse)) := by
  have r := (adjudged h).1
  obtain ⟨_,_,_,_,q,t,g,s,_⟩ := extent _ _ _ r
  obtain ⟨_,_,_,_,_,_,w,_,_,_,_,e,_⟩ := ((title ..).mp r).1
  obtain ⟨_,_,l,k,f,o,_,p,_⟩ := e
  exact ⟨(fixedInstrument _ _ _ r).2,g.symm ▸ p,s,q,t,t.symm ▸ w,f,o,l,k,
    fun b _ => by cases b <;> decide⟩
end Dogma.Personal.Transfer.SuretyOutcome
