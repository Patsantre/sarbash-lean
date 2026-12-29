import Dogma.SuretyNewParty
import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Personal.Refusal

structure Request where
  offered : Item Delivery
  otherProper : Bool
  personal : Bool
structure Denial where
  proposal : Key
  byWhom : Person
  when_ : Moment

def good (b : Bond) (p : Person) (r : Request) :=
  let a := r.offered
  r.otherProper && b.conduct == .doAct && a.deal == b.deal && a.what.forKey == b.key &&
    (a.what.giver == b.debtor || (a.what.giver == p && !r.personal)) &&
    a.what.recipient == b.creditor && a.what.object == b.object &&
    decide (0 < b.units) && a.what.units == b.units

def stops (b : Bond) (p : Person) (r : Request) (cut : Moment) (ds : List Denial) :=
  good b p r && ds.any fun d => d.proposal == r.offered.uid && d.byWhom == b.creditor &&
    r.offered.time.earlier d.when_ && d.when_.through cut

theorem stop_iff (b p r cut ds) : stops b p r cut ds = true ↔
    let a := r.offered
    r.otherProper=true ∧ b.conduct=.doAct ∧ a.deal=b.deal ∧ a.what.forKey=b.key ∧
    (a.what.giver=b.debtor ∨ (a.what.giver=p ∧ r.personal=false)) ∧ a.what.recipient=b.creditor ∧
    a.what.object=b.object ∧ 0 < b.units ∧ a.what.units=b.units ∧
    ∃ d ∈ ds, d.proposal=a.uid ∧ d.byWhom=b.creditor ∧ a.time.earlier d.when_=true ∧ d.when_.through cut=true := by
  simp [stops,good,List.any_eq_true,and_assoc]

def loan : Bond := ⟨7,6,5,.agreement,1,2,.doAct,.money 1,70⟩
def showCash (actor recipient cash part : Nat) : Request :=
  ⟨⟨10,6,⟨4,0⟩,⟨part,actor,recipient,.money 1,cash⟩⟩,true,false⟩
def refused : Denial := ⟨10,2,⟨5,0⟩⟩
def after (actor recipient cash part day : Nat) :=
  stops loan 3 (showCash actor recipient cash part) ⟨day,0⟩ [refused]

theorem actual (a b c d day) :
    after a b c d day = true ↔ d=7 ∧ (a=1 ∨ a=3) ∧ b=2 ∧ c=70 ∧ 5 ≤ day := by
  rw [after,stop_iff]
  simp [loan,showCash,refused,Moment.before_iff,Moment.through_iff,and_assoc]
  omega

theorem distinction :
    let x := showCash 3 2 70 7
    after 1 2 70 7 5=true ∧ after 3 2 70 7 5=true ∧ after 3 2 70 7 4=false ∧
    after 4 2 70 7 5=false ∧ after 1 3 70 7 5=false ∧ after 3 2 70 8 5=false ∧
    after 3 2 69 7 5=false ∧ stops loan 3 x ⟨5,0⟩ []=false ∧
    stops loan 3 {x with otherProper:=false} ⟨5,0⟩ [refused]=false ∧
    stops loan 3 {x with personal:=true} ⟨5,0⟩ [refused]=false ∧
    stops loan 3 x ⟨5,0⟩ [{refused with proposal:=11}]=false ∧
    stops loan 3 x ⟨5,0⟩ [{refused with byWhom:=1}]=false ∧
    stops loan 3 x ⟨5,0⟩ [{refused with when_:=⟨4,0⟩}]=false ∧
    stops loan 3 x ⟨5,0⟩ [{refused with when_:=⟨4,1⟩}]=true := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Refusal
