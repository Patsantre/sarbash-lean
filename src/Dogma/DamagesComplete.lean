import Dogma.DamagesConsensus
set_option autoImplicit false
namespace Dogma.Injury.Selection
open Obligations.Damages.PenaltyRecovery (Kind Remedy)
open Obligations.Penalty (DamagesRule)

def accepts (s : Moment) (xs : List (Item Action)) :=
  xs.all (fun a => evidence s a != Evidence.conflict)

theorem fill (e : Evidence) : e≠.conflict ↔ ∃ b, e.allows b=true := by
  cases e <;> decide



theorem existsFirst (s xs) : accepts s xs=true ↔ ∃ r, BasisFor s xs r := by
  induction xs with
  | nil => exact ⟨fun _ => ⟨none,.free⟩,fun _ => rfl⟩
  | cons x xs ih =>
    have step : accepts s (x::xs)=true ↔
        evidence s x≠.conflict ∧ accepts s xs=true := by simp [accepts]
    rw [step,fill,ih]
    constructor
    · rintro ⟨⟨b,k⟩,r,q⟩
      cases b
      · exact ⟨_,.skip k q⟩
      · exact ⟨_,.take k q⟩
    rintro ⟨r,z⟩
    cases z with
    | skip h t => exact ⟨⟨false,h⟩,_,t⟩
    | take h t => exact ⟨⟨true,h⟩,_,t⟩

theorem subset (s xs) (f : Item Action → Bool) (h : accepts s xs=true) :
    accepts s (xs.filter f)=true := by
  rw [accepts,List.all_eq_true] at *
  exact fun y hy => h y ((List.mem_filter ..).mp hy).1

theorem neverLost (v t u s xs) (h : accepts s xs=true) (k : Kind) :
    ∃ r, r ∈ pick v t u s xs k := by
  cases k with
  | offset => exact ⟨.offset,by simp [pick]⟩
  | exclusive => exact ⟨.exclusive,by simp [pick]⟩
  | cumulative => exact ⟨.cumulative,by simp [pick]⟩
  | alternative =>
    obtain ⟨a,i⟩ := (existsFirst ..).mp (subset _ _ (qualifies v t u) h)
    have ok : ∃ r, r ∈ alternatives a := by
      cases a with
      | none => exact ⟨.chooseLoss,by simp [alternatives]⟩
      | some q =>
        cases q
        · exact ⟨_,List.mem_cons_self _ _⟩
        · exact ⟨_,List.mem_cons_self _ _⟩
    obtain ⟨r,j⟩ := ok
    exact ⟨r,(choices ..).mpr ⟨a,i,j⟩⟩

def knownSource (src : Option Source) :=
  src.all (fun z => z.applies != Evidence.conflict)




def firstCase (t : Event) (atTime s : Moment) (history : List (Item Action)) :=
  history.all fun y => !qualifies .recovery t atTime y || evidence s y==Evidence.no
def secured (reading v) (t : Event) (s history x src e a ps n) :=
  firstCase t x.time s history &&
    (knownSource src && accepts s (history++[x]) && decide (t.obligation.debtor≠t.obligation.creditor)) &&
    certain reading v t s history x src e a ps n

theorem secured_iff (reading v t s history x src e a ps n) :
    secured reading v t s history x src e a ps n=true ↔
    firstCase t x.time s history=true ∧ (∀ z, src=some z → ∃ b, z.applies.allows b=true) ∧
    (∃ r, BasisFor s (history++[x]) r) ∧
    t.obligation.debtor≠t.obligation.creditor ∧
    (let rows := settle v .after t x.time s (history++[x]) src e none a ps
     filed t s x=true ∧ rows≠[] ∧
     ∀ y ∈ rows, permits y.1 x.what.remedy=true ∧
       incompatibleCash y.1 (read t a x.time ps)=0 ∧
       sought reading x.what.remedy y.1 a.loss.units (read t a x.time ps).1
         (read t a x.time ps).2 y.2=n) := by
  have z : knownSource src=true ↔ (∀ w, src=some w → ∃ b, w.applies.allows b=true) := by
    cases src <;> simp [knownSource,Option.all,← fill]
  simp only [secured,Bool.and_eq_true,z,existsFirst,decide_eq_true_eq,certain_iff,and_assoc]

theorem everyChoice (reading v t s history x src e a ps n k r)
    (h : secured reading v t s history x src e a ps n=true)
    (q : k ∈ types t.obligation src)
    (found : r ∈ pick v t x.time s (history++[x]) k) :
    (r,n) ∈ petition reading v t s history x src e a ps := by
  have yes := ((Bool.and_eq_true ..).mp h).2
  obtain ⟨p,ne,all⟩ := (certain_iff ..).mp yes
  have existsRow : ∃ j w, (j,w) ∈ settle v .after t x.time s (history++[x]) src e none a ps := by
    cases f : settle v .after t x.time s (history++[x]) src e none a ps with
    | nil => exact (ne f).elim
    | cons y ys => exact ⟨y.1,y.2,List.mem_cons_self _ _⟩
  obtain ⟨j,w,z⟩ := existsRow
  obtain ⟨m,ord,sep,l,fee,cash,a1,a2,_⟩ := (settled ..).mp z
  obtain ⟨o,d,g,_⟩ := (right ..).mp l
  let b := remaining .after r a.charge.units (capOnly e none).1 (capOnly e none).2 fee cash
  have atRow : (r,b) ∈ settle v .after t x.time s (history++[x]) src e none a ps :=
    (settled ..).mpr ⟨m,ord,sep,(right ..).mpr ⟨o,d,g,k,q,found⟩,fee,cash,a1,a2,rfl⟩
  obtain ⟨permit,noCash,eq⟩ := all _ atRow
  exact (petition_iff ..).mpr ⟨(legalChoice_iff ..).mpr ⟨p,permit,b,atRow,eq⟩,noCash⟩

theorem everyMode (reading v t s history x src e a ps n k)
    (h : secured reading v t s history x src e a ps n=true)
    (q : k ∈ types t.obligation src) :
    ∃ r, r ∈ pick v t x.time s (history++[x]) k ∧
      (r,n) ∈ petition reading v t s history x src e a ps := by
  have pass := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp
    ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp h).1).2).1).2
  obtain ⟨r,found⟩ := neverLost v t x.time _ _ pass k
  exact ⟨r,found,everyChoice _ _ _ _ _ _ _ _ _ _ _ _ _ h q found⟩

theorem unambiguous (reading v t s history x src e a ps n m)
    (h : secured reading v t s history x src e a ps n=true)
    (q : secured reading v t s history x src e a ps m=true) : n=m := by
  obtain ⟨r,z⟩ := possibleAmount _ _ _ _ _ _ _ _ _ _ _ ((Bool.and_eq_true ..).mp h).2
  exact uniqueAmount _ _ _ _ _ _ _ _ _ _ _ r _ ((Bool.and_eq_true ..).mp q).2 z

theorem twoPrices (p d x y) :
    let costs := remaining .after .offset p d none x y
    sought .received .damages .offset d x y costs=d-(x+y) ∧
    sought .accrued .damages .offset d x y costs=d-(max p x+y) := by
  simp [sought,remaining,left,base,ceiling,before,Option.elim,
    Obligations.Penalty.DamagesRule.remaining,Obligations.Penalty.DamagesRule.split]
  omega
namespace Trials
open Redress.Fault.Trials (day)
open Forfeit.Court.Total.Trials (pair payIn)
def check39 (v : Lock) (p : Item Action) (src := both) :=
  let x := filing 9 .filed .damages
  let ps := [payIn 8 8 3 1]
  (certain .received v t (day 6) [p] x src (proveLoss 40) pair ps 39,
   secured .received v t (day 6) [p] x src (proveLoss 40) pair ps 39)
def conflict39 := {firstDemand with what:={firstDemand.what with proof:=.conflict}}
def early39 := {firstDemand with what:={firstDemand.what with known:=day 4}}
theorem oneUnit :
    check39 .request firstDemand=(false,false) ∧
    check39 .request {firstDemand with what:={firstDemand.what with proof:=.no}}=(false,false) ∧
    check39 .request {firstDemand with what:={firstDemand.what with proof:=.unknown}}=(false,false) ∧
    check39 .request conflict39=(true,false) ∧
    check39 .request early39=(true,false) ∧
    check39 .request firstDemand none=(true,true) ∧
    check39 .recovery firstDemand none=(true,true) ∧
    check39 .recovery early39 none=(true,false) ∧
    check39 .recovery conflict39 none=(true,false) ∧
    check39 .recovery firstDemand=(false,false) ∧
    check39 .request firstDemand (some {stated with applies:=.conflict})=(false,false) ∧
    secured .received .request t (day 6) [] (filing 9 .filed .damages) both (proveLoss 40) pair [] 40=true := by
  repeat' first | apply And.intro | rfl
def againstSelf (q : Person) :=
  let u : Event := {t with obligation:={t.obligation with creditor:=q}}
  let p := proveLoss 40
  let e := {p with incident:={p.incident with debt:=u.obligation}}
  let a := {pair with charge:={pair.charge with creditor:=q},loss:={pair.loss with creditor:=q}}
  let x := filing 9 .filed .damages
  let y := {x with what:={x.what with party:=q}}
  (certain .received .request u (day 6) [] y none e a [] 40,
   secured .received .request u (day 6) [] y none e a [] 40)

theorem parties :
    againstSelf 3=(true,true) ∧ againstSelf 2=(false,false) ∧ againstSelf 4=(true,true) :=
  ⟨rfl,rfl,rfl⟩
end Trials
end Dogma.Injury.Selection
