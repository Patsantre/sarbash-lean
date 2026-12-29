import Dogma.ThirdLoss

set_option autoImplicit false
namespace Dogma.ThirdLoss.Tests
open Competition



def t (i : Nat) : Moment := ⟨12,i⟩
def debt : Bond := ⟨41,51,61,.agreement,11,22,.doAct,.money 1,120⟩

def paid40 : Replacement.Facts :=
  {t := {frame := {principal := debt,proposal := ⟨81,51,t 1,⟨41,33,22,.money 1,40⟩⟩},
         due := t 2},received := true,independentInterest := true}

def lien : Cession.Bundle.Satellite :=
  {term := {key := 71},deal := 51,primaryKey := 41,holder := 22,kind := .collateral,
   since := t 0,amount := some 90}

def root (pledged : Bool) : Origin :=
  ⟨paid40,.equivalent,{},true,if pledged then some lien else none⟩

def market (opens price close : Nat) : CreditSafeguard.Market :=
  ⟨51,71,t close,[⟨t 1,45⟩,⟨t opens,price⟩]⟩

def reference (opens price : Nat) :=
  CreditSafeguard.evaluate (dossier .text (root true) lien (market opens price 4))
    (some ⟨82,51,t 2,⟨33,41,71⟩⟩)

def previous (opens price : Nat) :=
  (reference opens price).map fun y =>
    (y.portion.remaining,y.portion.acquired.units,y.actual.price,y.control.price,y.loss)

def transfer (id i who n : Nat) : Item Delivery := ⟨id,51,t i,⟨41,11,who,.money 1,n⟩⟩
def oldReceipt : Receipts := {regular := some (transfer 83 5 22 45)}

def firstFile (opens price : Nat) : File :=
  ⟨root true,[],⟨82,51,t 2,⟨33,11,41,81,71,.sellAt 45⟩⟩,.auction (market opens price 4),t 4,120⟩

def actual (f : File) (r : Receipts) :=
  (audit .text f r).map fun z =>
    (z.seats.live.original,z.seats.live.successor,z.actual.drawn.old,z.control.drawn.old,z.lost)



theorem changedLoss44 :
    previous 3 75 = some (80,40,45,75,30) ∧
    previous 3 74 = some (80,40,45,74,29) ∧
    actual (firstFile 3 75) oldReceipt = previous 3 75 ∧
    actual (firstFile 3 74) oldReceipt = previous 3 74 ∧
    previous 2 75 = some (80,40,75,75,0) ∧
    actual (firstFile 2 75) oldReceipt = some (80,40,45,75,30) := by
  repeat' first | apply And.intro | rfl



def deed (id i src dst qty : Nat) : Deed :=
  ⟨⟨id,51,41,11,src,dst,t i⟩,⟨src,dst,true,true,qty⟩,true⟩

def chain (n : Nat) : List Event :=
  (if n = 0 then [] else [.receive .original (transfer 82 2 22 n)]) ++
    [.cede .original (deed 83 3 22 44 (80-n)),.cede .original (deed 84 4 44 55 (80-n))]

def trial (n : Nat) (src : Source) (act : Act) (quota : Nat) : File :=
  ⟨root (match src with | .auction _ => true | _ => false),chain n,
   ⟨85,51,t 5,⟨33,11,41,81,src.key,act⟩⟩,src,t 7,quota⟩

def auction (n quota : Nat) := trial n (.auction (market 6 75 7)) (.sellAt 45) quota
def plain (n quota : Nat) (act : Act) := trial n (.account 72 75) act quota
def locked (n quota : Nat) := plain n quota (.freeze 30)
def seized (n quota : Nat) := plain n quota (.collect 30)

def cash (n : Nat) : Receipts := {regular := some (transfer 87 9 55 n)}
def forced (n : Nat) : Receipts := {cash n with seized := some (transfer 86 8 33 30)}
def full : Receipts := {cash 60 with junior := some (transfer 88 10 33 15)}

def portion (pledged : Bool) : Replacement.Portion :=
  ⟨22,80,{debt with creditor := 33,units := 40},(root pledged).terms⟩

def saleRecord (pledged : Bool) : Record :=
  ⟨portion pledged,⟨55,33,⟨60,40⟩⟩,⟨75,45,0,false⟩,
    ⟨⟨45,0⟩,⟨45,0⟩,⟨15,40⟩⟩,⟨⟨60,15⟩,⟨60,15⟩,⟨0,25⟩⟩⟩

def rule (v : Voice) (tst : Test) (a : Remedy := .unspecified) : Rule :=
  ⟨v,⟨true,false⟩,tst,a⟩

def check (v : Voice) (tst : Test) (x : File) (r : Receipts) :=
  (evaluate (rule v tst) x r).map (·.decision)



theorem sameSequence :
    actual (auction 0 120) (cash 45) = some (80,40,45,75,30) ∧
    actual (locked 0 120) (cash 45) = some (80,40,45,75,30) ∧
    audit .motive (auction 20 120) (cash 45) = some (saleRecord true) ∧
    audit .text (auction 20 120) (cash 45) = some (saleRecord true) ∧
    audit .motive (locked 20 120) (cash 45) = some (saleRecord false) ∧
    audit .text (locked 20 120) (cash 45) = some (saleRecord false) := by
  repeat' first | apply And.intro | rfl


theorem both (v : Voice) :
    (∀ y, Permitted (rule v .opportunity) (auction 20 120) (cash 45) y ↔
      y = ⟨saleRecord true,.barred,.openQuestion⟩) ∧
    (∀ y, Permitted (rule v .opportunity) (locked 20 120) (cash 45) y ↔
      y = ⟨saleRecord false,.barred,.openQuestion⟩) := by
  have a : evaluate (rule v .opportunity) (auction 20 120) (cash 45) =
      some ⟨saleRecord true,.barred,.openQuestion⟩ := by cases v <;> rfl
  have b : evaluate (rule v .opportunity) (locked 20 120) (cash 45) =
      some ⟨saleRecord false,.barred,.openQuestion⟩ := by cases v <;> rfl
  simp [← evaluate_iff,a,b,eq_comm]

theorem priorityWithLoss (v : Voice) :
    let z := saleRecord false
    z.actual.full ∈ outcomes .originalFirst z.seats.live 45 ∧
    z.control.full ∈ outcomes .originalFirst z.seats.live 75 ∧
    (cash 45).money ∈ outcomes .originalFirst z.seats.live 45 ∧
    (cash 45).money.fresh = 0 ∧
    check v .receipts (locked 20 120) (cash 45) = some .barred ∧
    check v .relative (locked 20 120) (cash 45) = some .unshown ∧
    (∀ n, (Reachable z.seats z.stock.baseline n ∧ ¬ Reachable z.seats z.stock.pool n) ↔
      46 ≤ n ∧ n ≤ 60) := by
  have h := ((both v).2 _).mpr rfl |>.1
  have k : HistoryLaw v (locked 20 120) (cash 45) (saleRecord false) := h
  have a := both_first k rfl
  refine ⟨a.1,a.2.1,a.2.2.1,rfl,by cases v <;> rfl,by cases v <;> rfl,fun n => ?_⟩
  exact missing_iff k n

theorem margin (v : Voice) :
    check v (.material 14) (locked 20 120) (cash 45) = some .barred ∧
    check v (.material 15) (locked 20 120) (cash 45) = some .unshown ∧
    check v .receipts (auction 20 0) {} = some .unshown ∧
    check v .opportunity (auction 20 0) {} = some .barred ∧
    check v .receipts (locked 20 45) (cash 45) = some .unshown ∧
    check v .receipts (locked 20 46) (cash 45) = some .barred ∧
    check v .opportunity (locked 34 120) (cash 45) = some .barred ∧
    check v .opportunity (locked 35 120) (cash 45) = some .unshown := by
  cases v <;> repeat' first | apply And.intro | rfl

def seizedRecord : Record :=
  {saleRecord false with
    stock := ⟨75,45,30,false⟩
    actual := ⟨⟨45,0⟩,⟨45,0⟩,⟨15,10⟩⟩}



theorem afterSeizure (v : Voice) :
    (forced 45).money = ⟨45,30⟩ ∧
    (forced 45).money ∈ outcomes .ratio ⟨60,40⟩ 75 ∧
    (forced 45).money ∉ outcomes .originalFirst ⟨60,40⟩ 75 ∧
    evaluate (rule v .receipts) (seized 20 120) (forced 45) =
      some ⟨seizedRecord,.barred,.openQuestion⟩ ∧
    evaluate (rule v .receipts .prevent) (seized 20 120) (forced 45) =
      some ⟨seizedRecord,.barred,.prevented seizedRecord.control⟩ ∧
    evaluate (rule v .receipts .redirect) (seized 20 120) (forced 45) =
      some ⟨seizedRecord,.barred,.redirected 15 ⟨0,25⟩⟩ ∧
    evaluate (rule v .relative .redirect) (seized 20 120) (forced 45) =
      some ⟨seizedRecord,.unshown,.openQuestion⟩ := by
  refine ⟨rfl,?_,?_,?_⟩
  · simp only [all_iff,Allowed,priority]; decide
  · rw [first_iff]; decide
  · cases v <;> repeat' first | apply And.intro | rfl



theorem reversed (v : Voice) :
    ⟨0,30⟩ ∉ outcomes .originalFirst ⟨45,40⟩ 30 ∧
    (forced 45).money ∈ outcomes .originalFirst ⟨45,40⟩ 75 ∧
    check v .opportunity (seized 35 120) (forced 45) = some .unshown ∧
    check v .receipts (seized 35 120) (forced 45) = some .unshown := by
  simp only [first_iff]
  exact ⟨by decide,rfl,by cases v <;> rfl,by cases v <;> rfl⟩

def notice (readers : List Person) :=
  plain 20 120 (.demand ⟨55,true,readers,[]⟩ 66)

theorem disclosure (v : Voice) :
    actual (notice []) full = some (60,40,60,60,0) ∧
    check v .receipts (notice []) full = some .unshown ∧
    check v .opportunity (notice []) full = some .unshown ∧
    check v .interests (notice []) full = some .barred ∧
    check v .interests (notice [66]) full = some .unshown := by
  cases v <;> repeat' first | apply And.intro | rfl



theorem noMoneyTest (v : Voice) :
    ¬ ∃ f : Seats → Allocation → Allocation → Receipts → Verdict,
      ∀ x r y, evaluate (rule v .interests) x r = some y →
        f y.record.seats y.record.actual y.record.control r = y.decision := by
  let results : Allocation := ⟨⟨60,15⟩,⟨60,15⟩,⟨0,25⟩⟩
  let z := fun b => Record.mk (portion false) ⟨55,33,⟨60,40⟩⟩ ⟨75,75,0,b⟩ results results
  have a : evaluate (rule v .interests) (notice []) full =
      some ⟨z true,.barred,.openQuestion⟩ := by cases v <;> rfl
  have b : evaluate (rule v .interests) (notice [66]) full =
      some ⟨z false,.unshown,.openQuestion⟩ := by cases v <;> rfl
  rintro ⟨f,h⟩
  have impossible : Verdict.barred = .unshown := (h _ _ _ a).symm.trans (h _ _ _ b)
  contradiction



def lateSale := trial 20 (.auction (market 8 75 7)) (.sellAt 45) 120

theorem deficitOnly (v : Voice) :
    audit v lateSale (cash 45) =
      some {saleRecord true with stock := ⟨45,45,0,false⟩, control := (saleRecord true).actual} ∧
    check v .opportunity lateSale (cash 45) = some .unshown ∧
    check v .opportunity (auction 20 120) (cash 45) = some .barred := by
  cases v <;> repeat' first | apply And.intro | rfl

def scope (v : Voice) (old fresh : Bool) (f : File) (r : Receipts) :=
  (evaluate ⟨v,⟨old,fresh⟩,.opportunity,.unspecified⟩ f r).map (·.decision)

def otherActor (who : Person) : File :=
  let x := locked 0 120
  {x with
    prior := [.receive .third (transfer 82 2 33 5),.cede .original (deed 83 3 22 55 80),
              .cede .third (deed 84 4 33 77 35)]
    use := {x.use with what := {x.use.what with actor := who}}}

theorem parties (v : Voice) :
    scope v false false (firstFile 3 75) oldReceipt = some .barred ∧
    scope v false false (locked 20 120) (cash 45) = some .outside ∧
    scope v true false (locked 20 120) (cash 45) = some .barred ∧
    (audit v (otherActor 77) (cash 45)).map (·.seats) = some ⟨55,77,⟨80,35⟩⟩ ∧
    scope v true false (otherActor 77) (cash 45) = some .outside ∧
    scope v true true (otherActor 77) (cash 45) = some .barred ∧
    audit v (otherActor 33) (cash 45) = none := by
  cases v <;> repeat' first | apply And.intro | rfl

def reason (interest received : Bool) : File :=
  {locked 20 120 with root :=
    {root false with f := {paid40 with independentInterest := interest,received := received}}}



theorem grounds :
    audit .text (reason false true) (cash 45) = some (saleRecord false) ∧
    audit .motive (reason false true) (cash 45) = none ∧
    audit .text (reason true false) (cash 45) = none ∧
    audit .motive (reason true false) (cash 45) = none := by
  repeat' first | apply And.intro | rfl

def altered (u : Exercise) :=
  let x := locked 20 120
  {x with use := {x.use with what := u}}

def command := (locked 20 120).use.what

theorem rejectUse :
    audit .text (altered {command with actor := 22}) (cash 45) = none ∧
    audit .text (altered {command with origin := 83}) (cash 45) = none ∧
    audit .text (altered {command with debt := 42}) (cash 45) = none ∧
    audit .text (altered {command with asset := 71}) (cash 45) = none ∧
    audit .text (locked 20 120) (cash 46) = none ∧
    audit .text (locked 20 120) {regular := some (transfer 87 9 22 45)} = none ∧
    audit .text (locked 20 120) {regular := some (transfer 83 9 55 45)} = none ∧
    audit .text (locked 20 120) {regular := some (transfer 87 6 55 45)} = none ∧
    audit .text (seized 20 120) (cash 45) = none ∧
    audit .text (auction 20 120) {} = none ∧
    audit .text (plain 20 120 (.freeze 41)) (cash 34) = none ∧
    audit .text (plain 20 120 (.sellAt 45)) (cash 45) = none := by
  repeat' first | apply And.intro | rfl

def badChain (d : Deed) : File :=
  {locked 20 120 with prior := [.receive .original (transfer 82 2 22 20),
    .cede .original (deed 83 3 22 44 60),.cede .original d]}

def exhausted (w : Wing) (toWhom n : Nat) : File :=
  {plain 20 0 (.freeze 1) with prior := [.receive w (transfer 82 2 toWhom n)]}

theorem rejectChain :
    audit .text (badChain (deed 84 4 22 55 60)) (cash 45) = none ∧
    audit .text (badChain (deed 84 4 44 55 61)) (cash 45) = none ∧
    audit .text (badChain (deed 84 4 44 55 59)) (cash 45) = none ∧
    audit .text (badChain (deed 84 3 44 55 60)) (cash 45) = none ∧
    audit .text (badChain {deed 84 4 44 55 60 with permitted := false}) (cash 45) = none ∧
    audit .text (exhausted .original 22 80) {} = none ∧
    audit .text (exhausted .third 33 40) {} = none ∧
    check .text .opportunity (exhausted .third 33 39) {} = some .barred ∧
    check .text .opportunity (exhausted .original 22 79) {} = some .unshown := by
  repeat' first | apply And.intro | rfl



theorem reprice (v : Voice) :
    ∃ b, CreditSafeguard.evaluate (dossier v (root true) lien (market 6 75 7))
      (some (instruction (auction 20 120))) = some b ∧
      b.actual.pool = 45 ∧ b.control.pool = 75 ∧ b.loss = 30 ∧
      (saleRecord true).risk = 15 := by
  have h : HistoryLaw v (auction 20 120) (cash 45) (saleRecord true) :=
    (((both v).1 _).mpr rfl).1
  obtain ⟨b,old,portion,lo,hi,_⟩ := sale_link h lien (market 6 75 7) 45 rfl rfl rfl rfl rfl
  refine ⟨b,old,lo,hi,?_,rfl⟩
  have k := (CreditSafeguard.evaluate_iff ..).mp old
  have bal := (CreditSafeguard.balances _ _ _ old).1
  have cap : b.cap = 90 := Option.some.inj k.1.2.1.symm
  rw [((CreditSafeguard.distribution_iff ..).mp k.2.2.1).2,
      ((CreditSafeguard.distribution_iff ..).mp k.2.2.2.1).2,
      CreditSafeguard.collected_eq,CreditSafeguard.collected_eq,portion,cap] at bal
  change 45 + b.loss = 75 at bal
  omega

end Dogma.ThirdLoss.Tests
