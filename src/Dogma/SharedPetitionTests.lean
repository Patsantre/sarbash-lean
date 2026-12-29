import Dogma.SharedPetitionWork

set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 3800000
namespace Dogma.Forfeit.SharedPetition.Tests
open Redress
open Redress.Fault.Trials (day file no harm)
open Shared.Trials (context broad faultOnly)




def delivery : Incident := ⟨Redress.Cases.part,day 4,.defective⟩
def facts : Shared.Facts := ⟨true,true,.unknown,false,false,false,false,false⟩
def exampleFile (standard : Fault.Standard) (g : Option Fault.Degree) (fine : Nat) : File :=
  let f := file false no no 6
  let f := {f with facts := {f.facts with basis := .statute 22 standard}}
  let d : Day := ⟨{f with breach := delivery, grade := g.map (fun t => (day 5,t))},1,false⟩
  let title : Title :=
    ⟨delivery.debt,.quality,day 1,none,.money 1,⟨.contract,⟨fine,0,none⟩⟩⟩
  let h : History := ⟨title,4,day 7,.business,.text,fun _ => d⟩
  ⟨h,fun _ => true,1,33,17,delivery,day 5,facts,some .deliberate⟩

def sale := exampleFile .fault (some .simple) 40
def proof333 (state : Evidence) (filed : Bool) : Court.Proofs :=
  let t := day 6
  let motions : List Court.Motion := if filed then [⟨33,17,2,true,t⟩] else []
  ⟨⟨33,17,2,3⟩,day 7,motions,⟨t,state⟩,⟨t,.yes⟩,⟨t,.yes⟩,false⟩

theorem withoutContractWork :
    accrued sale = some 400000 ∧ debtorResult sale = .culpable ∧
    Court.sameMatter (matter sale 40) (proof333 .no false) = true ∧
    (proof333 .no false).requests = [] ∧
    compare .finding sale 2 Court.text 40 (proof333 .no false) = (true,false) ∧
    compare .finding sale 2 Court.text 40 (proof333 .yes false) = (true,false) ∧
    compare .finding sale 2 Court.text 40 (proof333 .yes true) = (true,true) ∧
    mayAsk404 .finding sale 3 = false ∧ mayAsk404 .finding sale 4 = false ∧
    proposal .finding sale 2 35 = true ∧ proposal .finding sale 2 30 = true ∧
    proposal .finding sale 2 0 = false ∧ proposal .finding sale 2 40 = false := by
  repeat' first | apply And.intro | rfl

theorem realized : Scope .finding sale ∧ Contribution sale := by
  exact ((mayAsk404_iff .finding sale 2).mp rfl).2

theorem changes :
    let unknown := {sale with creditorDegree := none}
    let cleared := {unknown with acts := {facts with blame := .no}}
    let conflict := {sale with acts := {facts with blame := .no}}
    let one := exampleFile .fault (some .simple) 1
    mixed unknown = .unknown ∧ mayAsk404 .finding unknown 2 = false ∧
    mixed cleared = .no ∧ mayAsk404 .finding cleared 2 = false ∧
    mixed conflict = .conflict ∧ mayAsk404 .finding conflict 2 = false ∧
    mayAsk404 .finding {sale with creditorDegree := some .simple} 2 = true ∧
    mayAsk404 .finding {sale with creditorDegree := some .gross} 2 = true ∧
    mayAsk404 .finding {sale with acts := {facts with creditorCaused := false}} 2 = false ∧
    mayAsk404 .finding {sale with acts := {facts with debtorCaused := false}} 2 = false ∧
    mayAsk404 .finding {sale with noted := day 8} 2 = false ∧
    mayAsk404 .finding {sale with incident := {delivery with event := day 5}} 2 = false ∧
    mayAsk404 .finding {sale with choice := fun _ => false} 2 = false ∧
    mayAsk404 .finding {sale with fine := 7} 2 = false ∧
    mayAsk404 .finding (exampleFile .fault (some .simple) 0) 2 = false ∧
    mayAsk404 .finding one 2 = true ∧ proposal .finding one 2 0 = false ∧
    proposal .finding one 2 1 = false := by
  decide

def injury : Damage := ⟨harm,⟨day 5,.yes⟩,day 5,.no,.no⟩
def unlinked := {injury with loss := {harm with linked := false}}
def later :=
  let a := {facts with blame := .no, grewThroughCreditor := true}
  {sale with creditorDegree := none, acts := {a with reasonable := true, skipped := true, couldPrevent := true}}

theorem damages :
    review .finding context sale 2 injury =
      (true,[(⟨true,false,false⟩,.fixed ⟨.must,false,false⟩)]) ∧
    review .finding context sale 2 {injury with shown := ⟨day 5,.unknown⟩} = (true,[]) ∧
    review .finding context sale 2 {injury with shown := ⟨day 5,.no⟩} = (true,[]) ∧
    review .finding context sale 2 {injury with shown := ⟨day 6,.yes⟩} = (true,[]) ∧
    review .finding context sale 2 {injury with shown := ⟨day 3,.yes⟩} = (true,[]) ∧
    review .finding context sale 2 unlinked = (true,[]) ∧
    review .finding context sale 2 {injury with loss := {harm with victim := 2}} = (true,[]) ∧
    review .finding context sale 2 {injury with loss := {harm with units := 0}} = (true,[]) ∧
    review .finding context sale 2 {injury with date := day 8} = (true,[]) ∧
    review .finding faultOnly later 2 {injury with growth := .yes} =
      (false,[(⟨false,true,false⟩,.fixed ⟨.neither,true,false⟩)]) ∧
    review .finding faultOnly later 2 {injury with omission := .yes} =
      (false,[(⟨false,false,true⟩,.fixed ⟨.neither,false,true⟩)]) ∧
    review .finding context later 2 injury =
      (false,[(⟨false,false,false⟩,.fixed ⟨.neither,false,true⟩)]) ∧
    review .finding context {sale with creditorDegree := none} 2 injury =
      (false,[(⟨false,false,false⟩,.fixed ⟨.neither,false,false⟩),
              (⟨true,false,false⟩,.fixed ⟨.must,false,false⟩)]) := by
  repeat' first | apply And.intro | rfl

theorem jointWitness :
    Scope .presumption sale ∧ SameReview sale injury ∧
      ∃ e, Shared.Division.Witness (hearing sale injury) e := by
  have h : (Shared.Episodes.mk true false false,
      Shared.Division.Basis.Answer.fixed ⟨.must,false,false⟩) ∈
      issues .finding context sale injury := List.Mem.head []
  obtain ⟨same,w,_⟩ := (issues_iff ..).mp h
  exact ⟨((reading_iff ..).mp realized.1).1,same,_,w⟩

theorem regimes :
    let risk := exampleFile .risk none 40
    let burden := exampleFile .fault none 40
    debtorResult risk = .risk ∧ debtorResult burden = .burden ∧
    mayAsk404 .finding (exampleFile .grave (some .simple) 40) 2 = false ∧
    mayAsk404 .finding (exampleFile .grave (some .gross) 40) 2 = true ∧
    mayAsk404 .finding (exampleFile .grave (some .deliberate) 40) 2 = true ∧
    review .finding context risk 2 injury =
      (true,[(⟨true,false,false⟩,.fixed ⟨.must,false,false⟩)]) ∧
    review .finding broad risk 2 injury =
      (true,[(⟨true,false,false⟩,.fixed ⟨.may,false,false⟩)]) ∧
    review .finding context burden 2 injury =
      (false,[(⟨true,false,false⟩,.openIssue)]) ∧
    review .presumption context burden 2 injury =
      (true,[(⟨true,false,false⟩,.fixed ⟨.must,false,false⟩)]) := by
  intro risk burden
  repeat' first | apply And.intro | rfl



def twoDays (b : Nat) : File :=
  let t := {sale.history.title with chosen := ⟨.contract,⟨0,100,none⟩⟩}
  let d := row sale
  let addDay := fun i =>
    let f := {d.file with breach := {delivery with event := day i}, wrongful := ⟨day i,.yes⟩}
    {d with base := if i = 4 then b else 1000, file := f}
  {sale with history := {sale.history with title := t, day := addDay}, count := 2}

theorem otherDay :
    accrued (twoDays 0) = some 100000 ∧ mixed (twoDays 0) = .yes ∧
    (row (twoDays 0)).base = 0 ∧ mayAsk404 .finding (twoDays 0) 2 = false ∧
    accrued (twoDays 1) = some 100100 ∧ mayAsk404 .finding (twoDays 1) 2 = true ∧
    proposal .finding (twoDays 1) 2 9 = false := by
  decide

theorem noIntegerCut (r x p n) (one : accrued x = some 10000) :
    proposal r x p n = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,_,_,b,amount,u,v⟩ := (proposal_iff ..).mp h
  have eq : b * 10000 = 1 * 10000 := Option.some.inj (amount.symm.trans one)
  have small : b = 1 := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 10000) eq
  rw [small] at v
  exact Nat.not_lt_of_ge u v

open Court.Work.Trials (job written report worked)
open Contract (Record dossier checkAmount)




def jointDay := {job with impediment := false, otherCause := true, sharedDays := [4]}
def fair := {report true with obvious := ⟨day 6,.no⟩}
def original : Record := ⟨written,jointDay,4,4,true,none⟩
def found := {original with customerGrade := some (day 5,.simple)}
def excused := {found with job := {jointDay with contractorBlame := false}}

theorem oldCalculation :
    Court.Work.daysOf jointDay 4 = [4] ∧ Court.Work.room jointDay 4 = 10 ∧
    Fault.visible (Court.Work.afterCalculation 4 fair).obvious (day 7) = .no ∧
    Court.power Court.text (Court.Work.fileOf written jointDay 35)
      (Court.Work.afterCalculation 4 fair) = false ∧
    Court.Work.role jointDay true 4 40 = .must ∧
    worked jointDay fair 35 35 = some ⟨40,0,5,0,35⟩ ∧
    worked jointDay fair 35 34 = none ∧ worked jointDay fair 40 40 = none ∧
    worked jointDay fair 30 30 = some ⟨40,0,10,0,30⟩ ∧ worked jointDay fair 29 29 = none ∧
    Court.Work.role excused.job true 4 40 = .neither ∧
    worked excused.job fair 35 35 = none ∧ worked excused.job fair 40 40 = some ⟨40,0,0,0,40⟩ ∧
    worked {jointDay with sharedDays := [5]} fair 35 35 = none ∧
    worked jointDay {fair with about := ⟨33,7,10,21⟩} 35 35 = none := by
  decide

theorem burdenGap :
    (row (dossier original)).file = ((Court.Work.claim jointDay true 100).day 4).file ∧
    (row (dossier original)).file.facts.inBusiness = false ∧
    debtorResult (dossier original) = .burden ∧
    (Court.Work.fileOf written jointDay 35).enterprise = true ∧
    (matter (dossier original) 35).enterprise = false ∧
    Court.Work.role jointDay false 4 40 = .neither ∧
    Court.Work.role jointDay true 4 40 = .must ∧
    worked jointDay fair 35 35 = some ⟨40,0,5,0,35⟩ ∧
    accrued (dossier original) = some 400000 ∧
    mayAsk404 .finding (dossier original) 10 = false ∧
    mayAsk404 .presumption (dossier original) 10 = true ∧
    checkAmount .finding original 35 = false ∧ checkAmount .presumption original 35 = true := by
  decide

theorem originalWithoutCreditorFault :
    let changed := {original with job := {original.job with contractorBlame := false}}
    debtorResult (dossier changed) = .burden ∧
    accrued (dossier changed) = some 400000 ∧
    Court.Work.daysOf changed.job 4 = [4] ∧ (dossier changed).acts.creditorCaused = true ∧
    mayAsk404 .presumption (dossier changed) 10 = false ∧
    checkAmount .presumption changed 35 = false := by
  decide

theorem proved40 :
    debtorResult (dossier found) = .culpable ∧ accrued (dossier found) = some 400000 ∧
    compare .finding (dossier found) 10 Court.text 40 fair = (true,false) ∧
    compare .finding (dossier found) 10 Court.text 35 {fair with requests := []} = (true,false) ∧
    mayAsk404 .finding (dossier found) 20 = false ∧
    checkAmount .finding found 35 = true ∧ checkAmount .finding found 30 = true ∧
    checkAmount .finding found 29 = false ∧ checkAmount .finding found 40 = false := by
  decide




theorem removeOne :
    {found with customerGrade := none} = original ∧
    {found with job := {found.job with contractorBlame := false}} = excused ∧
    Court.Work.daysOf excused.job 4 = [4] ∧ Court.Work.room excused.job 4 = 10 ∧
    debtorResult (dossier excused) = .culpable ∧ accrued (dossier excused) = some 400000 ∧
    (dossier excused).acts.creditorCaused = true ∧
    mayAsk404 .finding (dossier excused) 10 = false ∧
    mayAsk404 .presumption (dossier excused) 10 = false ∧
    checkAmount .finding excused 35 = false ∧ checkAmount .presumption excused 35 = false ∧
    checkAmount .finding {found with customerGrade := none} 35 = false ∧
    checkAmount .finding {found with customerGrade := some (day 7,.simple)} 35 = false ∧
    checkAmount .finding {found with ownCause := false} 35 = false ∧
    checkAmount .finding {found with job := {jointDay with otherCause := false}} 35 = false := by
  refine ⟨rfl,rfl,?_⟩
  decide

def blocked := {found with date := 2, job := {job with otherCause := true, sharedDays := [2]}}
theorem excludedDay :
    Court.Work.daysOf blocked.job 4 = [] ∧
    Court.Work.atRate blocked.job false 100 4 = some 400000 ∧
    Court.Work.atRate blocked.job true 100 4 = some 200000 ∧
    mayAsk404 .finding (dossier blocked) 10 = false ∧
    worked blocked.job fair 15 15 = none ∧
    worked blocked.job fair 20 20 = some ⟨40,20,0,0,20⟩ := by
  decide

theorem replay35 :
    checkAmount .finding found 35 = true ↔
      ∃ z, Court.Work.hear written jointDay fair 4 35 35 = some z := by
  exact Contract.replay_iff .finding found fair 40 40 35
    rfl rfl rfl rfl rfl (by decide) (by decide) rfl

end Dogma.Forfeit.SharedPetition.Tests
