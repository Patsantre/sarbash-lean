import Dogma.ChattelOrder
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Trials

def f : File := ⟨2,81,⟨10,0⟩⟩
def machine (p k lo hi : Nat) (s : Option Moment := none) : Claim :=
  ⟨⟨p,4,p,.agreement,2,p,.doAct,.thing k,1⟩,k,.owner,true,true,p,⟨lo,0⟩,⟨hi,0⟩,⟨8,1⟩,s⟩
def six := machine 6 81 4 6
def applicants (lo hi i) := [six,machine 7 i lo hi]
def row (lo hi i) :=
  let xs := applicants lo hi i
  let cs := candidates (xs.filter (live f))
  let tag := if only cs 6 then 6 else if only cs 7 then 7 else 0
  if !regular f xs then [12,0,9,0,0,0] else
  [if cs.any (fun x => x.debt.creditor==6) then 1 else 0,
   if cs.any (fun x => x.debt.creditor==7) then 1 else 0,tag,if tag==0 then 1 else 0]

def a := {six with filed:=some ⟨9,2⟩}
def b := machine 7 81 6 8 (some ⟨9,1⟩)
def late := {b with low:=⟨7,0⟩}
def req (x : Claim) : Request :=
  ⟨⟨x.debt,x.due,x.debt.answer,none,none,[],true,true,false⟩,x.terms,true⟩

theorem dates_iff (lo hi i) :
    regular f (applicants lo hi i)=true ↔ lo≤hi ∧ hi≤10 := by
  simp [regular,applicants,dates,six,machine,Many.distinct,f,Moment.inside,Moment.through_iff]
  omega

theorem clock :
    row 6 8 81=[1,1,0,1] ∧ row 7 8 81=[1,0,6,0] ∧
    row 3 3 81=[0,1,7,0] ∧ row 3 3 82=[1,0,6,0] ∧
    row 6 4 81=[12,0,9,0,0,0] ∧ row 6 4 82=[12,0,9,0,0,0] ∧
    order .direct .impossible f [a,late] a .debtor (req a)=some .creation ∧
    order .direct .impossible f [late,a] a .debtor (req a)=some .creation ∧
    order .direct .impossible f [a,b] b .debtor (req b)=some .suit ∧
    order .direct .impossible f [b,a] b .debtor (req b)=some .suit ∧
    order .direct .pending f [a,b] b .debtor (req b)=none ∧
    priority .impossible [a,{b with filed:=a.filed}] 7=none ∧
    priority .impossible [a,{b with filed:=a.filed}] 6=none ∧
    priority .impossible [a,b,machine 9 81 2 3] 7=none := by
  repeat' first | apply And.intro | rfl

theorem custodian :
    order .direct .impossible f [a,b] b (.custody true) (req b)=none ∧
    order .throughDebtor .impossible f [a,b] b (.custody true) (req b)=some .suit ∧
    order .throughDebtor .impossible f [a,b] b (.custody false) (req b)=none ∧
    order .throughDebtor .impossible f [a,b] b (.acquired 9 .owner true) (req b)=none ∧
    order .throughDebtor .impossible f [a,b] b (.acquired 9 .rent true) (req b)=some .suit ∧
    order .direct .impossible f [a,b] b .debtor {req b with safeguarded:=false}=none ∧
    order .direct .impossible f [a,b] b .debtor {req b with terms:=6}=none ∧
    order .direct .impossible f [a,b] b .debtor (req a)=none ∧
    order .direct .impossible f [a,b,b] b .debtor (req b)=none := by
  repeat' first | apply And.intro | rfl

def breach : Incident := ⟨a.debt,⟨8,1⟩,.missing⟩
def harm : Loss := ⟨43,4,6,6,2,⟨9,3⟩,true,1,7⟩
theorem damage :
    (compensate .delivery true .independent a breach f.cut harm true).isSome=true ∧
    (compensate .delivery true .value a breach f.cut harm true).isSome=false ∧
    (compensate .value false .value a breach f.cut harm true).isSome=true ∧
    (compensate .value false .value b breach f.cut harm true).isSome=false ∧
    (compensate .value false .value a breach f.cut harm false).isSome=false := by
  repeat' first | apply And.intro | rfl
def samePerson (x : Claim) := {x with debt:={x.debt with creditor:=6},terms:=77}
theorem laterClaim :
    let y := samePerson late
    let z := samePerson b
    priority .pending [a,y] 6=some .creation ∧
    order .direct .pending f [a,y] a .debtor (req a)=some .creation ∧
    order .direct .pending f [a,y] y .debtor (req y)=none ∧
    order .direct .pending f [a,z] a .debtor (req a)=none ∧
    order .direct .impossible f [a,z] z .debtor (req z)=some .suit ∧
    order .direct .impossible f [a,z] a .debtor (req a)=none ∧
    compensate .value false .value {a with individual:=false} breach f.cut harm true=none ∧
    compensate .value false .value {a with thing:=2} breach f.cut harm true=none ∧
    compensate .value false .value {a with high:=⟨8,2⟩} breach f.cut harm true=none ∧
    (consequence breach f.cut harm true).isSome=true := by
  repeat' first | apply And.intro | rfl

def atPosition (v : Timeliness) (i : Nat) :=
  let y := {b with filed:=some ⟨8,i⟩}
  orderWith v .direct .impossible f [a,y] y .debtor (req y)

theorem earlySuit :
    atPosition .atDecision 0 = some .suit ∧ atPosition .mature 0 = none ∧
    atPosition .mature 1 = some .suit ∧ atPosition .mature 2 = some .suit ∧
    atPosition .expired 1 = none ∧ atPosition .expired 2 = some .suit ∧
    order .direct .impossible f [a,b] b .debtor
      {req b with suit:={(req b).suit with due:=⟨8,0⟩}} = none ∧
    order .direct .impossible f [{a with filed:=some ⟨7,0⟩},b] b .debtor (req b) = none ∧
    compensate .value false .value a {breach with event:=⟨8,0⟩} f.cut harm true=none := by
  repeat' first | apply And.intro | rfl

end Dogma.Redress.Chattel.Trials
