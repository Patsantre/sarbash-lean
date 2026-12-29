import Dogma.TermRevisionDecision
import Dogma.FeeTermsTests

set_option autoImplicit false
namespace Dogma.Unilateral.TermRevision.Tests
open Fees.Terms
open Fees.Terms.Tests (event amendFor)

def debt : Bond := ⟨4,7,1,.agreement,20,10,.doAct,.work 1,1⟩
def base : Pact := ⟨variation.c,debt,⟨10,some 77⟩,.agreement,⟨.band 8 12,[],false⟩,
  false,2,.silent⟩
def gratis := {base with charge := .gratis}
def paid := {base with charge := .due amend}
def prepay := {paid with charge := .due {amend with when := .advance}}
def copies (a b : Pact) : Item Copies := ⟨7,7,⟨2,1⟩,((10,a),(20,b))⟩
def mail := {sent with what := required variation}
def draft (p : Pact) (edit : Edit) : Letter := ⟨mail,7,debt,p.current,edit⟩
def file (p : Pact) (edit : Edit := .term 12) : File :=
  ⟨variation,copies p p,draft p edit,[event 0],writing,[]⟩
def review := evaluate .duration .quotation
def output (x : File) := (review x).revised
def changed : Option State := some ⟨12,some 77⟩



theorem legacy (cs : List Condition) (a : AccountAt) (one : (atCut a).notice = [mail]) :
    (review {file paid with events := cs, account := a}).measure = amendFor cs a := by
  let x := {file paid with events := cs, account := a}
  have h : Mandate .duration x := (authorized_iff ..).mp rfl
  have b : ¬ Ban x := by rw [← barred_iff]; exact Bool.false_ne_true
  have unique : Bound x := by
    intro e he _ _
    change e ∈ (atCut a).notice at he
    rw [one] at he
    simpa using he
  exact preserves .duration .quotation x amend h rfl b (by change 3 ≠ 4; decide) (.inl unique)

theorem wording :
    review (file base) = ⟨some .silent,false,some uncharged,changed⟩ ∧
    review (file gratis) = ⟨some .gratis,false,some uncharged,changed⟩ ∧
    review {file base with account := {writing with paid := []}} =
      ⟨some .silent,false,some uncharged,changed⟩ ∧
    review (file paid) = ⟨some (.due amend),false,some ⟨some .alter,20,0⟩,changed⟩ ∧
    review {file base with signed := copies base paid} = ⟨none,false,none,none⟩ ∧
    review {file base with signed := copies base gratis} = ⟨none,false,none,none⟩ := by
  repeat' first | apply And.intro | rfl

def ban : Rule := ⟨7,10,.alter,.statute⟩
def restricted (p : Pact) (r := ban) := review {file p with prohibitions := [r]}

theorem prohibitions :
    restricted base = ⟨some .silent,true,some uncharged,changed⟩ ∧
    restricted gratis = ⟨some .gratis,true,some uncharged,changed⟩ ∧
    restricted paid = ⟨some (.due amend),true,none,none⟩ ∧
    restricted paid {ban with side := 20} = review (file paid) ∧
    restricted paid {ban with kind := .leave} = review (file paid) ∧
    restricted paid {ban with deal := 8} = review (file paid) := by
  repeat' first | apply And.intro | rfl

def atEvent (p : Pact) (cs : List Condition) (a := writing) :=
  output {file p with events := cs, account := a}

theorem timing :
    atEvent paid [event 0] = changed ∧ atEvent base [event 0] = changed ∧
    atEvent paid [event 1] = none ∧ atEvent base [event 1] = none ∧
    atEvent paid [event 2] = none ∧ atEvent base [event 2] = none ∧
    atEvent paid [] = none ∧ atEvent base [] = none ∧
    atEvent paid [event 0] {writing with day := ⟨6,9⟩} = none ∧
    atEvent base [event 0] {writing with day := ⟨6,9⟩} = none ∧
    atEvent base [event 0] {writing with properLag := false} = none ∧
    atEvent base [event 0] {writing with waitFor := 1} = none ∧
    atEvent base [{event 0 with time := ⟨2,1⟩}] = none ∧
    atEvent base [{event 0 with what := (20,77)}] = none ∧
    atEvent base [{event 0 with deal := 8}] = none ∧
    atEvent base [{event 0 with uid := 9}] = none ∧
    atEvent paid [{event 0 with uid := 9}] = none := by
  repeat' first | apply And.intro | rfl

def now (prior : Bool) : File :=
  {file {base with prior := prior, lag := 0} with
    q := {variation with prior := prior}
    account := {writing with waitFor := 0, day := mail.time}}
def unconditional (p : Pact) :=
  {file {p with current := ⟨10,none⟩} with events := []}

theorem notice :
    output (now false) = changed ∧ output (now true) = none ∧
    output {now true with account := {(now true).account with day := ⟨5,2⟩}} = changed ∧
    output (unconditional base) = some ⟨12,none⟩ ∧
    output (unconditional paid) = some ⟨12,none⟩ ∧
    atEvent base [event 0] scenario = none ∧ atEvent paid [event 0] scenario = none ∧
    atEvent base [event 0] {writing with notice := []} = none ∧
    atEvent base [event 0] {writing with notice := [mail,{mail with uid := 90,time := ⟨7,1⟩}]} =
      changed := by
  repeat' first | apply And.intro | rfl

def pay (p : Pact) (ps : List (Item Delivery)) :=
  review {file p with account := {writing with paid := ps}}
def goods := {paid with charge := .due {inKind with kind := .alter}}

theorem accounts :
    (pay prepay [item 10]).measure = some ⟨none,20,0⟩ ∧
    (pay prepay [item 10]).revised = none ∧
    (pay prepay [item 30]).revised = changed ∧
    (pay prepay [item 30 99]).measure = some ⟨none,30,0⟩ ∧
    (pay prepay [item 37]).measure = some ⟨some .alter,0,7⟩ ∧
    (pay base [item 37]).measure = some uncharged ∧
    (pay base [{item 37 with uid := 12}]).measure = none ∧
    (pay paid [{item 37 with uid := 12}]).measure = none ∧
    output (file {paid with charge := .due {amend with amount := 0}}) = none ∧
    output (file {paid with charge := .due {amend with id := debt.key}}) = none ∧
    output (file {paid with charge := .due {amend with toWhom := 99}}) = none ∧
    output (file goods) = none ∧
    (evaluate .duration .gloss (file goods)).measure = some ⟨some .alter,1,0⟩ ∧
    (evaluate .duration .gloss (file goods)).revised = changed := by
  repeat' first | apply And.intro | rfl

def period (l : Faith.Authority) (n : Nat) :=
  file {base with limits := ⟨l,[],false⟩} (.term n)

theorem limitsOfPeriod :
    output (period .none 12) = none ∧ output (period .open 12) = changed ∧
    output (period .open 0) = none ∧ output (period .open 10) = none ∧
    output (period (.band 8 12) 8) = some ⟨8,some 77⟩ ∧
    output (period (.band 8 12) 12) = changed ∧
    output (period (.band 8 12) 7) = none ∧ output (period (.band 8 12) 13) = none ∧
    output (period (.band 1 11) 12) = none ∧
    (evaluate .shift .quotation (period (.band 1 11) 12)).revised = changed ∧
    (evaluate .shift .quotation (period (.band 2 2) 8)).revised = some ⟨8,some 77⟩ ∧
    (evaluate .shift .quotation (period (.band 2 2) 13)).revised = none ∧
    (evaluate .shift .quotation (period (.band 8 12) 12)).revised = none := by
  repeat' first | apply And.intro | rfl

def flexible (p : Pact) (joint : Bool) :=
  {p with limits := ⟨.band 8 12,[some 88,none],joint⟩}
def other := {event 0 with what := (10,88)}
def tryChange (p : Pact) (joint : Bool) (e : Edit) (a := event 0) :=
  output {file (flexible p joint) e with events := [a]}

theorem edits :
    output (file {base with limits := ⟨.open,[],false⟩} (.condition (some 88))) = none ∧
    tryChange base false (.term 12) = changed ∧
    tryChange base false (.condition (some 88)) = some ⟨10,some 88⟩ ∧
    tryChange base false (.condition none) = some ⟨10,none⟩ ∧
    tryChange base false (.both 12 (some 88)) = none ∧
    tryChange base true (.both 12 (some 88)) = some ⟨12,some 88⟩ ∧
    tryChange paid true (.both 12 (some 88)) = some ⟨12,some 88⟩ ∧
    tryChange paid true (.both 12 none) = some ⟨12,none⟩ ∧
    tryChange base true (.both 13 (some 88)) = none ∧
    tryChange base true (.both 12 (some 99)) = none ∧
    tryChange base true (.both 10 (some 88)) = none ∧
    tryChange base true (.condition (some 88)) other = none ∧
    tryChange paid true (.both 12 (some 88)) other = none ∧
    tryChange base true (.condition none) other = none := by
  repeat' first | apply And.intro | rfl

def mixed (p : Pact) (a b : Bool) (rules exceptions : List Rule) : File :=
  {file {p with sides := ordinary a b} with
    q := {variation with c := ordinary a b,lawsAndTerms := rules,special := exceptions}}
def fromAgreement : Rule := ⟨7,10,.alter,.agreement⟩
def fromLaw : Rule := {fromAgreement with ground := .statute}

theorem grounds :
    output (mixed base true true [] []) = none ∧
    output (mixed base true true [fromLaw] []) = none ∧
    output (mixed {base with source := .statute} true true [fromLaw] []) = changed ∧
    output (mixed base true true [{fromAgreement with side := 20}] []) = none ∧
    output (mixed base true true [{fromAgreement with kind := .leave}] []) = none ∧
    output (mixed base true true [{fromAgreement with deal := 8}] []) = none ∧
    output (mixed base false true [fromAgreement] []) = changed ∧
    output (mixed paid false true [fromAgreement] []) = none ∧
    (review (mixed paid false true [fromAgreement] [])).prohibited = false ∧
    output (mixed base true false [fromAgreement] []) = none ∧
    output (mixed base true false [] [fromLaw]) = none ∧
    output (mixed base true false [fromAgreement] [fromLaw]) = changed := by
  repeat' first | apply And.intro | rfl

def letterOf (l : Letter) :=
  output {file base with letter := l, account := {writing with notice := [l.notice]}}
def wrong (w : Notice) := letterOf {draft base (.term 12) with notice := {mail with what := w}}

theorem substitutions :
    letterOf {draft base (.term 12) with edition := 8} = none ∧
    letterOf {draft base (.term 12) with debt := {debt with key := 5}} = none ∧
    letterOf {draft base (.term 12) with debt := {debt with object := .work 8}} = none ∧
    letterOf {draft base (.term 12) with previous := ⟨11,some 77⟩} = none ∧
    letterOf {draft base (.term 12) with previous := ⟨10,none⟩} = none ∧
    letterOf {draft base (.term 12) with notice := {mail with deal := 8}} = none ∧
    wrong ⟨10,99,.alter⟩ = none ∧ wrong ⟨20,10,.alter⟩ = none ∧
    wrong ⟨10,20,.leave⟩ = none ∧
    output {file base with signed := {copies base base with what := ((10,base),(99,base))}} = none ∧
    output {file base with signed := copies base (flexible base true)} = none := by
  repeat' first | apply And.intro | rfl




def inconsistent := {file paid with signed := copies paid (flexible paid true)}

theorem counterexample :
    old .quotation inconsistent amend = some ⟨some .alter,20,0⟩ ∧
    review inconsistent = ⟨none,false,none,none⟩ ∧
    review (file paid) = ⟨some (.due amend),false,some ⟨some .alter,20,0⟩,changed⟩ := by
  repeat' first | apply And.intro | rfl



def secondMail := {mail with uid := 91, time := ⟨5,3⟩}
def two (p : Pact) (e : Item Notice) : File :=
  {file p with
    events := [event 2]
    letter := {draft p (.term 12) with notice := e}
    account := {writing with notice := [mail,secondMail]}}

theorem between :
    old .quotation (two paid mail) amend = some ⟨some .alter,20,0⟩ ∧
    output (two paid mail) = none ∧ output (two base mail) = none ∧
    output (two paid secondMail) = changed ∧ output (two base secondMail) = changed ∧
    output (two base {secondMail with uid := 92}) = none ∧
    output (two paid {secondMail with uid := 92}) = none ∧
    output {two paid secondMail with account := {writing with notice := [secondMail,mail]}} = none ∧
    output {two base secondMail with account := {writing with notice := [secondMail,mail]}} = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Unilateral.TermRevision.Tests
