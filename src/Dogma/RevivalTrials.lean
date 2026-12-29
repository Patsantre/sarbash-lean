import Dogma.RevivalCase
set_option autoImplicit false
namespace Dogma.Edict.Revival.Tests
open Export

def history (a b u w : Nat) : History :=
  ⟨{order with issued:=day 0,starts:=day a},⟨40,.repeal,day b,true⟩,day u,day w⟩

def refuse (d : Moment) : Refusal := ⟨40,7,17,4,3,d,d,d,true⟩
def record (h : History) (xs : List Refusal) : File :=
  ⟨h,goods,day 11,[route],[],.original,false,xs⟩
def rule (a : Anchor) := Rule.mk a 2 false .atCut
def option (a : Anchor) := {rule a with asOf:=.retrospective}
def decision (h : History) (d : Moment) (v : Anchor) :=
  result .each (rule v) (record h [refuse d]) (day 20) (day 20)
def scene := history 4 10 6 12
def base := record scene []
def offer := record scene [refuse (day 11)]
def question (v : Logic) (f : File) := result v (rule .removal) f (day 20) (day 20)

theorem moment3803 :
    decision (history 1 8 1 8) (day 9) .start=.restored ∧
    decision (history 1 8 1 8) (day 9) .removal=.refused ∧
    decision (history 7 8 7 8) (day 9) .start=.refused ∧
    decision (history 1 6 1 6) (day 7) .start=.restored ∧
    decision (history 1 6 1 6) (day 7) .removal=.refused ∧
    decision scene (day 11) .start=.restored ∧
    decision scene (day 11) .news=.restored ∧
    decision scene (day 11) .removal=.refused ∧
    decision scene (day 11) .learned=.restored ∧
    decision scene (day 12) .removal=.refused ∧
    decision scene ⟨12,1⟩ .removal=.restored ∧
    decision scene (day 6) .start=.refused ∧
    decision scene (day 6) .removal=.restored ∧
    result .each {rule .removal with allowEarlier:=true}
      (record scene [refuse (day 6)]) (day 20) (day 20)=.refused := by
  repeat' first | apply And.intro | rfl

theorem contrast3809 :
    question .each base=.restored ∧ question .literal base=.restored ∧
    question .each {base with terms:=.bar}=.excepted ∧
    question .literal {base with terms:=.bar}=.restored ∧
    question .each {base with nature:=true}=.excepted ∧
    question .literal {base with nature:=true}=.restored ∧
    question .each offer=.refused ∧ question .literal offer=.restored ∧
    question .literal {offer with terms:=.bar}=.excepted ∧
    question .each {offer with terms:=.bar}=.excepted ∧
    question .each (record scene [{refuse (day 11) with to:=7}])=.restored ∧
    question .each (record scene [{refuse (day 11) with sentBy:=2}])=.restored ∧
    question .each (record scene [{refuse (day 11) with addressedAct:=41}])=.restored := by
  repeat' first | apply And.intro | rfl

def altered := {base with terms:=.later (day 18)}

theorem perspectives :
    output .each (option .removal) offer (day 10) (day 10)=
      some (.restored,some (goods,day 11),.revisable) ∧
    output .each (option .removal) offer (day 10) (day 11)=some (.refused,none,.fixed) ∧
    output .each (rule .removal) offer (day 10) (day 11)=
      some (.restored,some (goods,day 11),.unverified) ∧
    output .each (rule .removal) offer (day 11) (day 11)=some (.refused,none,.fixed) ∧
    output .each (rule .removal) altered (day 10) (day 11)=
      some (.restored,some (goods,day 18),.unverified) ∧
    output .each (rule .removal) base (day 11) (day 10)=none ∧
    output .each (rule .removal) {base with events:=
       {scene with liftedBy:={scene.liftedBy with order:=42}}} (day 10) (day 11)=none := by
  repeat' first | apply And.intro | rfl

def delayed := record scene [{refuse (day 11) with known:=day 13}]
theorem discovery :
    output .each (rule .removal) delayed (day 12) (day 12)=
      some (.restored,some (goods,day 11),.unverified) ∧
    output .each (rule .removal) delayed (day 12) (day 13)=some (.refused,none,.fixed) ∧
    output .each (option .removal) delayed (day 12) (day 12)=
      some (.restored,some (goods,day 11),.unverified) ∧
    output .each (option .removal) delayed (day 12) (day 13)=some (.refused,none,.fixed) := by
  repeat' first | apply And.intro | rfl

def earlier (t : Moment) := {refuse (day 10) with received:=t,known:=t}
theorem mustArrive :
    question .each (record scene [earlier (day 12)])=.refused ∧
    question .each (record scene [earlier ⟨12,1⟩])=.restored ∧
    question .each (record scene [{earlier (day 11) with effective:=false}])=.restored ∧
    question .each (record scene [{earlier (day 11) with debt:=9}])=.restored := by
  repeat' first | apply And.intro | rfl
end Dogma.Edict.Revival.Tests
