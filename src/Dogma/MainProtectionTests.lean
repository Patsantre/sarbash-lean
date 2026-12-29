import Dogma.MainProtection

namespace Dogma.Backing.Main
open Obligations.Security
open Return.Mortgage
set_option autoImplicit false



def collateral (f : Form) (owner : Person) : Protection :=
  ⟨⟨f.named,.pledge,owner,f.named.creditor,f.named.key,f.named.deal⟩,document f⟩

theorem identified (x f p) : Linked x (collateral f p) ↔
    f.named=x.bond ∧ x.bond.debtor≠x.bond.creditor ∧ p≠x.bond.creditor := by
  simp [Linked,Tied,collateral,document]
  intro h
  simp [h]

theorem notary (x f p) : entry x (collateral f p)=some false ↔
    f.named=x.bond ∧ x.bond.debtor≠x.bond.creditor ∧ p≠x.bond.creditor ∧
    (f.written=false ∨ (f.required=true ∧ f.certified=false)) := by
  rw [entry_iff,identified]
  cases a : f.written <;> cases b : f.required <;> cases c : f.certified <;>
    simp [collateral,document,mortgageForm,a,b,c,and_assoc]

theorem remains (x f p z)
    (h : entry x (collateral f p)=some false) :
    Result.mk true (some z) (some false) ∈ inspect x (collateral f p) ↔
      Admissible x ∧ x.binding.allows true=true ∧ Described x z := by
  rw [loss,and_iff_left ((entry_iff ..).mp h)] <;> simp [h]

theorem vanishes (x f p) (e : entry x (collateral f p)=some false)
    (v : Return.Reading) (a : Transaction) (link : a.lane.terms=x.bond) (d : Debt) :
    support v a f d=some 0 := by
  obtain ⟨name,_,_,bad⟩ := (notary ..).mp e
  exact invalid v a f d (name.trans link.symm) bad

namespace Trials
open Forms (advance)

def work : Bond := {advance with object:=.work 4,units:=1}
def file : File := ⟨work,⟨1,2⟩,⟨7,1⟩,⟨7,1⟩,[],.yes⟩
def form : Form := ⟨work,true,true,true,60⟩
def defect := {form with certified:=false}
def live := collateral form 10
def lost := collateral defect 10
def delivered (e : Nat) (who := 20) (n := 1) (item := Object.work 4) : Item Delivery :=
  ⟨e,17,⟨7,e⟩,⟨7,10,who,item,n⟩⟩
def first : Content := ⟨work,⟨0,1,0⟩,⟨7,1⟩,some work⟩
def withEvents (es : List (Item Delivery)) := inspect {file with events:=es} lost

theorem one :
    inspect file live=[⟨true,some first,some true⟩] ∧
    inspect file lost=[⟨true,some first,some false⟩] ∧
    entry file (collateral {defect with named:={work with source:=42}} 10)=none ∧
    entry file (collateral defect 20)=none ∧
    inspect {file with cut:=⟨7,0⟩} lost=[⟨true,some {first with demand:=none},some false⟩] ∧
    inspect {file with binding:=.no} lost=[⟨false,none,some false⟩] ∧
    inspect {file with binding:=.unknown} lost=
      [⟨false,none,some false⟩,⟨true,some first,some false⟩] ∧
    inspect {file with binding:=.conflict} lost=[] := by
  repeat' first | apply And.intro | rfl

theorem ledger :
    withEvents [delivered 1]=[⟨true,some ⟨work,⟨1,0,0⟩,⟨7,1⟩,none⟩,some false⟩] ∧
    withEvents [delivered 1 21]=[⟨true,some first,some false⟩] ∧
    withEvents [delivered 1 20 1 (.work 5)]=[⟨true,some first,some false⟩] ∧
    withEvents [{delivered 1 with deal:=18}]=[⟨true,some first,some false⟩] ∧
    withEvents [delivered 2]=[⟨true,some first,some false⟩] ∧
    withEvents [delivered 1,delivered 1]=[] ∧
    withEvents [{delivered 1 with time:=⟨1,1⟩}]=[] := by
  repeat' first | apply And.intro | rfl

def ban := {work with conduct:=.abstain,object:=.information 5}
def info := {file with bond:=ban,events:=[delivered 1 20 1 (.information 5)]}
def surety (p : Person) (b : Bool) : Protection :=
  ⟨⟨ban,.surety,p,20,7,17⟩,⟨7,.surety,b,none,false,false⟩⟩

theorem negative :
    inspect info (surety 34 false)=[⟨true,some ⟨ban,⟨0,1,0⟩,⟨7,1⟩,some ban⟩,some false⟩] ∧
    entry info (surety 10 false)=none ∧ entry info (surety 34 true)=some true := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Backing.Main
