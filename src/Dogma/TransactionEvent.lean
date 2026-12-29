import Dogma.SpecificAuthority
import Dogma.StatutoryDebt


set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Dogma.Origin.TransactionEvent
open Specific

def transaction (c : Circumstance) :=
  c.occurred && (c.kind == ActKind.agreement || c.kind == ActKind.unilateral)

theorem recognized (r : Reading) (c : Circumstance) :
    transaction c=true ↔ catalog r c=some .agreement ∨ catalog r c=some .unilateral := by
  simp [transaction,classifies_iff]
  cases c with
  | mk ok k ref => cases ok <;> cases k <;> simp [Classifies]

theorem inherited (r c) (b : Bond) (p : catalog r c=some b.basis) :
    transaction c=ByLaw.transaction b := by
  rw [Bool.eq_iff_iff,recognized r c,p,ByLaw.transaction_iff]
  simp



inductive Record where
  | meetingOf (m : Assembly) (proposals : List Proposal) (before : Option Bond) (change : Change)
  | declaration (ps : List Power) (w : Scope) (counter : Option Bond) (ready : Bool)

def examine : Record → Option (Circumstance × Effect)
  | .meetingOf m ps prev x =>
    (meeting m ps prev x).map fun e => (⟨true,.agreement,.none⟩,e)
  | .declaration ps w c z =>
    (perform ps w c z).map fun e => (⟨true,.unilateral,.none⟩,e)

def Authorized : Record → Circumstance → Effect → Prop
  | .meetingOf m ps prev x,c,e => c=⟨true,.agreement,.none⟩ ∧
     ps.filter (fun p => p.version==m.draft)=[⟨m.draft,prev,x⟩] ∧
     Permitted ⟨.bilateral m,false,false,0⟩ prev x e
  | .declaration ps w other ready,c,e => c=⟨true,.unilateral,.none⟩ ∧
     Permitted (action ps w other ready) w.original w.change e

theorem effects (d c e) : examine d=some (c,e) ↔ Authorized d c e := by
  have mapped (z : Option Effect) (u : Circumstance) :
      z.map (fun y => (u,y))=some (c,e) ↔ c=u ∧ z=some e := by
    cases z <;> simp [eq_comm]
  cases d <;> simp only [examine,Authorized,mapped,perform,meeting_iff,action_iff]

theorem belongs (d c e) (h : examine d=some (c,e)) :
    transaction c=true ∧ (c.kind=.agreement ↔
       ∃ m ps prev x, d=.meetingOf m ps prev x ∧ Agreed m) := by
  rw [effects] at h
  cases d with
  | meetingOf m ps prev x =>
    obtain ⟨rfl,_,r⟩ := h
    refine ⟨rfl,fun _ => ⟨m,ps,prev,x,rfl,?_⟩,fun _ => rfl⟩
    cases prev <;> cases x <;> simp [Permitted,Formation,CanChange] at r
    all_goals first | exact r.1.2.1 | exact r.1.1.2.1
  | declaration ps w other ready =>
    obtain ⟨rfl,_⟩ := h
    simp [transaction]

def signedVersion (m : Assembly) (p : Option Bond) (x : Change) :=
  examine (.meetingOf m [⟨1,p,x⟩] p x)

def priceLetter (ps : List Power) :=
  examine (.declaration ps ⟨10,some b,.replacePrice 7⟩ none false)

theorem contrast :
    signedVersion both none (.create b)=some (⟨true,.agreement,.none⟩,.established b) ∧
    signedVersion both (some b) (.replacePrice 7)=
      some (⟨true,.agreement,.none⟩,.altered {b with units:=7}) ∧
    signedVersion both (some b) .release=some (⟨true,.agreement,.none⟩,.ended) ∧
    signedVersion {both with rest:=[30]} (some b) .release=none ∧
    signedVersion {both with rest:=[30],votes:=⟨30,1⟩::both.votes} (some b) .release=
      some (⟨true,.agreement,.none⟩,.ended) ∧
    priceLetter []=none ∧
    priceLetter [⟨.statute,⟨10,some b,.replacePrice 7⟩⟩]=
      some (⟨true,.unilateral,.none⟩,.altered {b with units:=7}) ∧
    transaction ⟨true,.damage,.code⟩=false ∧
    transaction ⟨false,.agreement,.none⟩=false := by decide
def counter : Bond := {b with key:=6,debtor:=20,creditor:=10}
def offsetLetter (n : Nat) (other : Bond) (ok := true) :=
  let w := Scope.mk 10 (some b) (.offset n)
  examine (.declaration [⟨.statute,w⟩] w (some other) ok)

theorem notices :
    offsetLetter 4 counter=some (⟨true,.unilateral,.none⟩,.ended) ∧
    offsetLetter 2 counter=some (⟨true,.unilateral,.none⟩,.altered {b with units:=2}) ∧
    offsetLetter 4 counter false=none ∧
    offsetLetter 4 {counter with creditor:=11}=none ∧
    offsetLetter 4 {counter with key:=b.key}=none ∧
    offsetLetter 4 {counter with units:=3}=none := by decide
end Dogma.Origin.TransactionEvent
