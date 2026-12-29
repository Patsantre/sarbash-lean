import Dogma.OwnFaultBalance



set_option autoImplicit false
namespace Dogma.Defects.OwnFault.Tests
open Redress

def sale : Case := {supply with separateLapse := false}

def batch (n : Nat) : Input :=
  ⟨sale,true,Volunteer.aim,
   ⟨sale.frame.principal,6,2,⟨41,17,⟨5,3⟩,⟨7,10,61,n⟩⟩,61,sale.frame.proposal,9⟩,
   ⟨⟨7,1⟩,.yes⟩,some 51⟩

def d := batch 9
def t := batch 0

def pack : Incident := ⟨sale.frame.principal,⟨5,3⟩,.defective⟩
def hand : Incident := ⟨{sale.frame.principal with debtor := 30},⟨6,1⟩,.defective⟩

def file (i : Incident) : Fault.File :=
  ⟨Fault.Trials.info false,i,⟨⟨7,2⟩,.yes⟩,some (⟨7,2⟩,.simple),
    ⟨⟨⟨7,2⟩,.no⟩,⟨⟨7,2⟩,.no⟩⟩,[],some ⟨8,1⟩⟩

def files (x : Input) : Files := ⟨x.chain,file pack,file hand⟩

def bill : Expense :=
  ⟨sale.frame.principal,61,sale.frame.proposal,⟨51,17,7,20,10,⟨7,3⟩,true,2,40⟩⟩

def money (p n : Nat) : Bond := ⟨51,17,7,.derived 7,p,20,.doAct,.money 2,n⟩

def payment (id p n : Nat) : Item Delivery :=
  ⟨id,17,⟨9,id⟩,⟨51,p,20,.money 2,n⟩⟩

def first := payment 71 10 15
def second := payment 72 30 10
def partials := [first,second]
def full := partials ++ [payment 73 30 15]

def run (x : Input) (xs : Receipts := []) := evaluate .context x (files x) bill xs
def ask (x : Input) (xs : Receipts := []) := outstanding .context x (files x) bill xs

theorem comparison :
    d = sampled t 9 ∧ t = sampled d 0 ∧ d.c = t.c ∧
    inspect .context d = some ⟨some 30,none,some pack,some .preparation⟩ ∧
    inspect .literal t = some ⟨some 30,none,none,some .independent⟩ ∧
    action .context d .preparation = some pack ∧ action .context t .preparation = none ∧
    action .context d .independent = some hand ∧ action .context t .independent = some hand ∧
    judge .context d (files d) .preparation = some .culpable ∧
    judge .context t (files t) .preparation = none ∧
    judge .context t (files t) .independent = some .culpable ∧
    run d = some (.preparation,money 10 40,⟨0,40,0⟩) ∧
    run t = some (.independent,money 30 40,⟨0,40,0⟩) ∧
    gross .literal d (files d) bill .independent = none ∧
    gross .literal t (files t) bill .preparation = none := by
  repeat' first | apply And.intro | rfl

theorem populated :
    Available d ∧ Available t ∧
    Recoverable d (files d) bill partials .preparation (money 10 40) ⟨25,15,0⟩ ∧
    Recoverable t (files t) bill partials .independent (money 30 40) ⟨25,15,0⟩ := by
  exact ⟨((entry_iff .context d _).mp (show entry .context d = some (some 30,none) from rfl)).1,
    ((entry_iff .literal t _).mp (show entry .literal t = some (some 30,none) from rfl)).1,
    (evaluate_iff .context ..).mp rfl,(evaluate_iff .literal ..).mp rfl⟩

def delayed (x : Input) (p : Nat) :=
  {x with c := {x.c with separateLapse := true, asOf := ⟨8,p⟩}}

theorem boundaries :
    inspect .context (batch 2) = some ⟨some 30,none,none,none⟩ ∧
    inspect .context (batch 4) = some ⟨some 30,none,some pack,none⟩ ∧
    run (batch 4) = none ∧ inspect .context (batch 10) = none ∧
    inspect .context (delayed d 9) = some ⟨some 30,none,some pack,some .preparation⟩ ∧
    inspect .context (delayed d 10) = some ⟨some 30,some 10,some pack,some .preparation⟩ ∧
    inspect .context (delayed t 10) = some ⟨some 30,some 10,none,some .independent⟩ ∧
    ask (delayed d 9) = ask (delayed d 10) ∧ ask (delayed t 10) = some (.independent,money 30 40) := by
  repeat' first | apply And.intro | rfl

def amend (s : Chain) := inspect .context {d with chain := s}
def changed (p : Item Preparation) := amend {d.chain with pack := p}
def other (c : Case) := inspect .literal {d with c := c}

theorem identity :
    amend {d.chain with bond := {d.chain.bond with source := 44}} = none ∧
    amend {d.chain with delivery := {d.chain.delivery with uid := 99}} = none ∧
    amend {d.chain with lot := 62} = none ∧
    changed {d.chain.pack with what := {d.chain.pack.what with forKey := 8}} = none ∧
    changed {d.chain.pack with what := {d.chain.pack.what with byWhom := 30}} = none ∧
    changed {d.chain.pack with time := ⟨6,1⟩} = none ∧
    changed {d.chain.pack with uid := 8} = none ∧
    other {sale with frame := {sale.frame with directions := [Actor.instruction true false]}} = none ∧
    other {sale with frame := {sale.frame with jobs := [Actor.staff]}} = none ∧
    other {sale with delivered := false} = none ∧ other {sale with defect := false} = none ∧
    inspect .literal {d with complete := false} = none := by
  repeat' first | apply And.intro | rfl

def monetary : Input :=
  let c := Defects.incident (.money 2) false false true 10 false
  {d with
    c := c
    purpose := Volunteer.explain c .wantsClaim
    chain := {d.chain with bond := c.frame.principal,delivery := c.frame.proposal}}

def unproved (e : Evidence) : Input := {d with lab := {d.lab with fact := e}}
def removed (a : Fault.File) : Files := {files d with packing := a}
def careful : Fault.File :=
  {file pack with grade := none,review := ⟨⟨⟨7,2⟩,.yes⟩,⟨⟨7,2⟩,.yes⟩⟩}

theorem grounds :
    inspect .context monetary = none ∧
    inspect .context (unproved .unknown) = some ⟨some 30,none,some pack,none⟩ ∧
    run (unproved .unknown) = none ∧ run (unproved .no) = none ∧ run (unproved .conflict) = none ∧
    run {d with lab := ⟨⟨11,0⟩,.yes⟩} = none ∧ run {d with lab := ⟨⟨6,0⟩,.yes⟩} = none ∧
    judge .literal d (removed careful) .preparation = some .diligent ∧
    evaluate .literal d (removed careful) bill [] = none ∧
    evaluate .context d (files t) bill [] = none ∧
    evaluate .context d (removed (file hand)) bill [] = none ∧
    evaluate .context t {files t with handover := file pack} bill [] = none ∧
    evaluate .context d (files d) {bill with loss := {bill.loss with linked := false}} [] = none ∧
    evaluate .context t (files t) {bill with loss := {bill.loss with victim := 21}} [] = none ∧
    evaluate .context d (files d) {bill with loss := {bill.loss with atTime := ⟨6,0⟩}} [] = none ∧
    evaluate .context d (files d) {bill with delivery := {bill.delivery with uid := 9}} [] = none ∧
    evaluate .context {d with expenseId := some 7} (files d)
      {bill with loss := {bill.loss with id := 7}} [] = none ∧
    ask {d with expenseId := none} = none ∧
    outstanding .context d (files d) {bill with loss := {bill.loss with id := 52}} full = none := by
  repeat' first | apply And.intro | rfl

theorem receipts :
    ask d partials = some (.preparation,money 10 15) ∧
    ask t partials = some (.independent,money 30 15) ∧
    run t full = some (.independent,money 30 40,⟨40,0,0⟩) ∧
    ask d full = none ∧ ask t full = none ∧
    run d [payment 71 30 45] = some (.preparation,money 10 40,⟨40,0,5⟩) ∧
    ask t [payment 71 10 45] = none ∧
    run d [first,first] = none ∧ run d [second,first] = none ∧
    run d [payment 41 10 40] = none ∧
    run d [{first with time := bill.loss.atTime}] = none ∧
    run d [{first with time := ⟨11,0⟩}] = run d ∧
    run t [{second with what := {second.what with forKey := 52}}] = run t ∧
    run d [{first with what := {first.what with recipient := 25}}] = none := by
  repeat' first | apply And.intro | rfl




theorem counterexample :
    quality .context d.c = some 30 ∧
    Fault.award .business .text (files d).packing d.c.asOf bill.loss = some (money 10 40) ∧
    Actors.costOf d.c (.quality .context)
      ⟨.transfer bill.delivery,(files d).handover,bill.bond⟩ bill.loss 30 = some (money 30 40) ∧
    gross .context d (files d) bill .independent = none ∧
    ask d = some (.preparation,money 10 40) ∧ ask d [payment 71 30 40] = none := by
  repeat' first | apply And.intro | rfl

end Dogma.Defects.OwnFault.Tests
