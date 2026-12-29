import Dogma.ChattelRoll
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Redress.Chattel.Roll.Tests
open Trials

def contract (h : Harm) : Case :=
  ⟨f,[a,late],a,.debtor,req a,.pending,.direct,breach,harm,h,true,[]⟩
def cash (n : Nat) : Item Delivery :=
  ⟨51,4,⟨9,4⟩,⟨43,2,6,.money 1,n⟩⟩
def item : Item Delivery := ⟨52,4,⟨9,5⟩,⟨6,2,6,.thing 81,1⟩⟩
def response (h : Harm) (e : Election) (xs : List (Item Delivery)) :=
  resolve {contract h with tape:=xs} e

theorem alternatives :
    response .value .delivery []=some (some .creation,none) ∧
    response .value .value []=some (none,some ⟨0,7,0⟩) ∧
    response .value .value [cash 2]=some (none,some ⟨2,5,0⟩) ∧
    response .value .value [cash 7]=some (none,some ⟨7,0,0⟩) ∧
    response .value .value [item]=some (none,none) ∧
    response .value .delivery [item]=some (none,none) ∧
    response .value .delivery [cash 2]=none ∧
    response .value .delivery [cash 7,item]=none ∧
    response .value .value [cash 7,item]=none ∧
    response .independent .delivery []=some (some .creation,some ⟨0,7,0⟩) ∧
    response .independent .delivery [cash 2]=some (some .creation,some ⟨2,5,0⟩) ∧
    response .independent .delivery [cash 2,item]=some (none,some ⟨2,5,0⟩) ∧
    response .independent .delivery [cash 7,item]=some (none,some ⟨7,0,0⟩) ∧
    response .independent .delivery [cash 2,{item with uid:=51}]=none ∧
    response .independent .delivery [item,cash 2]=none ∧
    response .independent .delivery [{cash 2 with time:=⟨9,2⟩}]=none ∧
    response .value .value [{cash 2 with what:=⟨43,2,7,.money 1,2⟩}]=none ∧
    response .value .value [{cash 2 with time:=⟨10,1⟩}]=some (none,some ⟨0,7,0⟩) ∧
    compensate .value false .value a {breach with kind:=.forbidden} f.cut harm true=none := by
  repeat' first | apply And.intro | rfl

def noted (h : Harm) (t : Moment) (xs : List (Item Delivery)) :=
  let c := contract h
  {c with request:={c.request with suit:={c.request.suit with completed:=some t}},tape:=xs}
theorem oneRecord :
    resolve (noted .value item.time []) .value=none ∧
    resolve (noted .value item.time [item]) .value=some (none,none) ∧
    resolve (noted .value ⟨9,4⟩ [item]) .value=none ∧
    resolve (noted .value item.time [{item with what:={item.what with recipient:=7}}]) .value=none ∧
    resolve (noted .value item.time [cash 7]) .value=none ∧
    resolve (noted .value ⟨10,1⟩ []) .value=some (none,some ⟨0,7,0⟩) ∧
    resolve (noted .independent item.time [item]) .delivery=some (none,some ⟨0,7,0⟩) ∧
    resolve {contract .value with request:=req late} .value=none ∧
    resolve {contract .value with request:={req a with suit:={(req a).suit with closed:=some ⟨8,0⟩}}}
      .value=none := by
  repeat' first | apply And.intro | rfl

def premature := {a with due:=⟨11,1⟩,filed:=none,defaulted:=false}
def generic := {a with individual:=false}

theorem group :
    Nature.accepts ⟨.permission,.lastResort⟩ (req generic).suit f.cut .seizure=true ∧
    order .direct .pending f [generic] generic .debtor (req generic)=none ∧
    priority .pending [premature,late] 6=some .creation ∧
    Roll.applicants f [premature,late]=[late] ∧
    order .direct .pending f [premature,late] late .debtor (req late)=some .creation ∧
    order .direct .pending f [a,late] late .debtor (req late)=none ∧
    order .direct .pending f [a,late] a .debtor (req a)=some .creation := by
  repeat' first | apply And.intro | rfl
end Dogma.Redress.Chattel.Roll.Tests
