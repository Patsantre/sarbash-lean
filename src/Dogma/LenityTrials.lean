import Dogma.Lenity
set_option autoImplicit false
set_option maxRecDepth 12000
namespace Dogma.Forfeit.Court.Trials
open Redress.Fault (Finding)
open Redress.Fault.Trials (day)
open Obligations.Penalty (Origin)
def caseOf (source : Origin) (biz : Bool) (amount : Nat) : Matter :=
  ⟨33,7,10,20,source,biz,biz,amount⟩
def note : Motion := ⟨33,7,10,true,⟨3,1⟩⟩
def evidence (b : Bool) : Finding := ⟨⟨3,1⟩,if b then .yes else .no⟩
def file (request clear rare danger : Bool) : Proofs :=
  ⟨⟨33,7,10,20⟩,⟨3,2⟩,if request then [note] else [],evidence clear,evidence rare,evidence danger,false⟩
def yes := file true true true true
def no := file false true false false
def firm := caseOf .contract true 3
def family := caseOf .contract false 3
def witness := {yes with requests:=[{note with sender:=9}]}
def early := {yes with requests:=[{note with filed:=⟨3,3⟩}]}
def lateProof := {yes with obvious:=⟨⟨3,3⟩,.yes⟩}
def amount (days : Nat) :=
  (Obligations.Penalty.Tariff.mk 0 100 none).scaledAt (100*days)/10000



def reduced (m : Matter) :=
  ((throughZero m.amount).reverse.filter (lowers .preserve m)).map fun n => [1,n,0]
def projected (m : Matter) (e : Proofs) (minimum : Nat) :=
  if !power text m e then [[0,m.amount,0]] else
  if (reduced m).isEmpty then (if minimum==0 then [[1,0,1]] else [[1,m.amount,0]])
  else reduced m
def question (d mode b p c r g : Nat) :=
  projected (caseOf .contract (b==1) (amount d)) (file (p==1) (c==1) (r==1) (g==1)) mode

theorem exactProjection (m n) :
    [1,n,0] ∈ reduced m ↔ 0<n ∧ n<m.amount := by
  have back (xs : List Nat) (i : Nat) : i ∈ xs.reverse ↔ i ∈ xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp [List.reverse_cons,Joint.append,ih,or_comm]
  simp [reduced,List.mem_map,List.mem_filter,lowers,back,throughZero_iff]
  omega

def classify (mode motion rare gain : Nat) :=
  let v := caseOf .increasedStatute true 290
  let f := file (motion==1) true (rare==1) (gain==1)
  let fromLaw := power text v f
  let fromDeal := power {text with increaseAsContract:=true} v f
  let disputed := mode==0 && fromLaw != fromDeal
  let describe := fun x : Bool => [x.toNat,disputed.toNat,(!x).toNat]
  if disputed then [describe fromLaw,describe fromDeal]
  else [describe (if mode==2 then fromDeal else fromLaw)]

theorem motion :
    power text firm witness=false ∧ power {text with allowWitness:=true} firm witness=true ∧
    power text firm early=false ∧ power text firm lateProof=false ∧
    power text firm {yes with requests:=[{note with docket:=19}]}=false ∧
    power text firm {yes with requests:=[{note with penalty:=17}]}=false ∧
    power text firm {yes with requests:=[{note with seeksReduction:=false}]}=false ∧
    power text firm {yes with obvious:=⟨day 2,.unknown⟩}=false ∧
    power text family no=true ∧ power text firm no=false ∧
    power text {firm with enterprise:=false} no=false ∧
    power {text with byActivity:=true} {firm with enterprise:=false} no=true ∧
    power text firm yes=true ∧ power {text with demandRealGain:=true} firm yes=false ∧
    power {text with demandRealGain:=true} firm {yes with alreadyReceived:=true}=true ∧
    power text firm {yes with danger:=evidence false,alreadyReceived:=true}=false := by
  repeat' first | apply And.intro | rfl

def current := {firm with source:=.statute}
theorem addressed :
    power text family no = true ∧
    power text {family with docket:=38} no = false ∧
    power text {family with penalty:=9} no = false ∧
    power text {family with debtor:=11} no = false ∧
    power text {family with creditor:=11} no = false ∧
    power text {family with creditor:=10} {no with about:=⟨33,7,10,10⟩} = false ∧
    power text {firm with creditor:=11} yes = false ∧
    power text {firm with creditor:=11} {yes with about:=⟨33,7,10,11⟩} = true := by decide

theorem options :
    power text current (file true true false false)=true ∧
    power {text with exceptionalForStatute:=true} current (file true true false false)=false ∧
    power {text with exceptionalForStatute:=true} current (file true true true false)=true ∧
    orders text .preserve firm yes=[3,2,1] ∧ orders text .preserve firm no=[3] ∧
    orders text .preserve {firm with amount:=1} yes=[1] ∧
    orders text .allowZero {firm with amount:=1} yes=[1,0] ∧
    question 3 0 1 1 1 1 1=[[1,1,0],[1,2,0]] ∧
    question 1 0 1 1 1 1 1=[[1,0,1]] ∧
    question 1 1 1 1 1 1 1=[[1,1,0]] ∧
    classify 0 1 0 0=[[1,1,0],[0,1,1]] ∧
    classify 0 0 1 1=[[0,0,1]] ∧ classify 0 1 1 1=[[1,0,0]] := by
  repeat' first | apply And.intro | rfl
end Dogma.Forfeit.Court.Trials
