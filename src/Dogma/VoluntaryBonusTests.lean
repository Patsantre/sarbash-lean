import Dogma.VoluntaryBonusReturn

set_option autoImplicit false
namespace Dogma.Conditions.VoluntaryBonus.Tests
open Music



def ordinary : List Clause :=
  [⟨21,.penalty,.breach⟩, ⟨22,.interest,.breach⟩, ⟨23,.damages,.breach⟩,
   ⟨24,.suspension,.breach⟩, ⟨25,.termination,.breach⟩, ⟨26,.security,.breach⟩]

def special : Clause := ⟨27,.other 80,.breach⟩
def direct : Clause := {special with trigger := .refusal}

def terms (a : Engagement) : File :=
  ⟨a,day,.yes,true,worlds,.instruction,some [21,22,23,24,25,26,27],ordinary ++ [special]⟩

def base := terms unpaid
def paidTen := terms full
def divided := {base with pass := [true]}
def bare := {base with clauses := ordinary ++ [direct]}
def binding := {base with step := .approval}


def size (n : Nat) (a : Engagement) := {a with bonus := {a.bonus with units := n}}
def offer (n : Nat) := terms (size n unpaid)
def given (n : Nat) := terms (size n (file 2 [paid 7 n,paid 8 40]))
def ask (n : Nat) : Bond := ⟨7,17,7,.enrichment,20,10,.doAct,.money 1,n⟩

theorem legacy :
    base = offer 10 ∧ paidTen = given 10 ∧ without paidTen (paid 7 10) = base ∧
    evaluate base = some ⟨.absolute 10,10,0,[]⟩ ∧ recognize base = some true ∧
    principal base false true = 10 ∧ principal base true false = 0 ∧
    collectible .author unpaid day = some 0 ∧
    (balance fee day unpaid.payments).openAmount = 0 ∧
    evaluate binding = some ⟨.absolute 10,10,10,ordinary ++ [special]⟩ ∧
    collectible .bindingApproval unpaid day = some 10 ∧ recognize binding = some false ∧
    paired paidTen (paid 7 10) (ask 10) = true ∧
    recovery paidTen (paid 7 10) (ask 10) = some none ∧
    recognize paidTen = none ∧ collectible .bindingApproval full day = some 0 := by decide

theorem seven :
    evaluate (offer 7) = some ⟨.absolute 10,7,0,[]⟩ ∧
    evaluate {offer 7 with step := .approval} = some ⟨.absolute 10,7,7,ordinary ++ [special]⟩ ∧
    paired (given 7) (paid 7 7) (ask 7) = true ∧
    recovery (given 7) (paid 7 7) (ask 7) = some none ∧
    evaluate (offer 0) = none ∧ paired (given 0) (paid 7 0) (ask 0) = false := by decide

theorem dependence :
    event base true true = event divided true true ∧
    event base false true ≠ event divided false true ∧
    evaluate divided = some ⟨.mixed 10,10,0,[]⟩ ∧ recognize divided = some false ∧
    evaluate {divided with outside := false} = none ∧
    power {base with pass := []} = some .outside ∧
    power {base with facts := .unknown} = none ∧
    recognize {base with facts := .unknown} = none ∧
    recognize {base with facts := .conflict} = none ∧
    evaluate {base with music := {unpaid with approvals := []}} = none ∧
    collectible .author {unpaid with approvals := []} day = some 0 := by decide

theorem hostile_term :
    power bare = power base ∧
    evaluate bare = some ⟨.absolute 10,10,0,[direct]⟩ ∧ recognize bare = some false ∧
    breachOnRefusal bare true = false ∧
    evaluate {base with clauses := ordinary} = none ∧
    evaluate {base with register := none} = none ∧
    evaluate {base with clauses := special :: base.clauses} = none ∧
    evaluate {base with register := some [21,22,23,24,25,26,27,27]} = none ∧
    evaluate {base with clauses := special :: ordinary} = evaluate base ∧
    recognize {base with register := some [], clauses := []} = some true := by decide



theorem zero_insufficient :
    ¬∃ predict : Option Nat → Option Power × Option Bool,
      ∀ g : File, evaluate g ≠ none →
        predict (Music.collectible .author g.music g.cut) = (power g,recognize g) := by
  rintro ⟨predict,p⟩
  have a := p base (by decide)
  have b := p divided (by decide)
  have same : (power base,recognize base) = (power divided,recognize divided) :=
    a.symm.trans b
  exact (by decide : (power base,recognize base) ≠ (power divided,recognize divided)) same

theorem even_with_control :
    ¬∀ (g : File) (r : Answer), evaluate g = some r →
      r.control = .absolute g.music.bonus.debtor → r.court = 0 → r.other = [] := by
  intro rule
  have wrong := rule bare ⟨.absolute 10,10,0,[direct]⟩ (by decide) rfl rfl
  contradiction

theorem scope :
    evaluate (terms {unpaid with approvals := [{consent 2 with what := ⟨20,10,80⟩}]}) = none ∧
    evaluate (terms {unpaid with approvals := [{consent 2 with what := ⟨10,20,81⟩}]}) = none ∧
    evaluate (terms (file 1 [paid 8 40])) = none ∧
    evaluate (terms (file 10 [paid 8 40])) = none ∧
    evaluate (terms (file 9 [paid 8 40])) = evaluate base ∧
    evaluate (terms (file 2 [])) = evaluate base ∧
    (balance fee day []).openAmount = 40 ∧
    evaluate (terms (file 2 [paid 8 40,{paid 8 40 with time := ⟨5,11⟩}])) = evaluate base ∧
    recovery {paidTen with cut := ⟨5,6⟩} (paid 7 10) (ask 10) = none ∧
    recovery {paidTen with cut := ⟨5,7⟩} (paid 7 10) (ask 10) = some none := by decide

def part := terms (file 2 [paid 7 6,paid 8 40])
def four : Item Delivery := {paid 7 4 with uid := 9,time := ⟨5,9⟩}
def finalPart := terms {file 2 [paid 7 6,paid 8 40,four] with voluntary := [7,9]}

theorem residual :
    evaluate part = some ⟨.absolute 10,4,0,[]⟩ ∧
    evaluate {part with step := .approval} = some ⟨.absolute 10,4,4,ordinary ++ [special]⟩ ∧
    credit part (paid 7 6) = some 6 ∧
    paired finalPart four (reverseClaim four) = true ∧
    paired part (paid 7 6) (ask 6) = false ∧
    evaluate (terms early) = none ∧
    collectible .author early day = some 0 ∧
    evaluate (terms (file 2 [paid 7 4,paid 7 4])) = none := by decide

theorem return_limits :
    recovery paidTen (paid 7 10) {ask 10 with debtor := 10,creditor := 20} = none ∧
    recovery paidTen (paid 7 10) {ask 10 with source := 8} = none ∧
    recovery paidTen (paid 7 10) {ask 10 with basis := .restitution} = none ∧
    recovery paidTen (paid 7 10) (ask 7) = none ∧
    recovery base (paid 7 10) (ask 10) = none ∧
    recovery (terms {full with voluntary := []}) (paid 7 10) (ask 10) = none ∧
    recovery (terms (file 8 [paid 7 10])) (paid 7 10) (ask 10) = none ∧
    recovery (terms (file 2 [paid 7 11])) (paid 7 11) (ask 11) = none ∧
    recovery paidTen (paid 8 40) (reverseClaim (paid 8 40)) = none ∧
    recovery {paidTen with facts := .unknown} (paid 7 10) (ask 10) = none ∧
    recovery {paidTen with register := none} (paid 7 10) (ask 10) = some none ∧
    recovery {paidTen with pass := [false]} (paid 7 10) (ask 10) = none ∧
    recovery {paidTen with step := .approval} (paid 7 10) (ask 10) = some none ∧
    paired {paidTen with step := .approval} (paid 7 10) (ask 10) = false := by decide


theorem possible (n : Nat) (positive : 0 < n) :
    paired (given n) (paid 7 n) (ask n) = true := by
  have omit : without (given n) (paid 7 n) = offer n := by
    simp [without,given,offer,terms,size,file,unpaid,List.erase]
  have amount : rest (offer n) = n := by
    change n - 0 = n
    rfl
  have consented : considered (offer n).music (offer n).cut = true := by
    simp [considered,offer,terms,size,unpaid,file,observed,through,paid,award,fee,consent,
      proper,monetary,EventKeys.disjoint,Trace.ordered,day,Moment.through,Moment.earlier,positive]
  have readyHere : ready (offer n) = true := by
    rw [ready,consented,amount]
    change (true && true && true && true && decide (0 < n) && true) = true
    simp [positive]
  have h := (ready_iff ..).mp ⟨readyHere,amount⟩
  have word : LastWord (offer n) := (lastWord_iff _).mpr ⟨exhaustive,rfl⟩
  have req : NeedsBreach (offer n) := by
    change ∀ c ∈ ordinary ++ [special], c.trigger = .breach
    simp [ordinary,special]
  rw [paired_iff,omit]
  refine ⟨h,h.safe_iff.mpr ⟨word,req⟩,rfl,?_⟩
  refine ⟨rfl,exhaustive true,(supported_iff ..).mp ?_⟩
  simp [supported,given,terms,size,file,observed,through,paid,award,fee,consent,
    proper,monetary,assessable,Bond.direct,liked,EventKeys.disjoint,Trace.ordered,
    volume,day,Moment.through,Moment.earlier,positive]

end Dogma.Conditions.VoluntaryBonus.Tests
