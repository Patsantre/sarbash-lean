import Dogma.RecoveryValue



set_option autoImplicit false
namespace Dogma.Redress.Release.Sign
open Delay
open Injury.Replace (NewDeal)

structure Inquiry where
  c : Calendar
  unit : Key
  miss : Moment
  d : NewDeal
  signed : Bool
  causal : Evidence
  letter : Option Refusal

def frame (x : Inquiry) : Need.History :=
  ⟨x.c,x.unit,.agreement x.d,x.causal,x.d.known,x.letter⟩

def related (x : Inquiry) :=
  x.c.debt.debtor != x.c.debt.creditor &&
    covers x.c ⟨0,x.c.debt.units⟩ x.miss && x.miss.earlier x.d.agreed &&
    x.signed && Need.purchase (frame x) {x.d with comparable:=.yes,replaces:=.yes}



def possibleAt (x : Inquiry) (t : Moment) :=
  related {x with signed:=true} && x.d.agreed.through t

def reason (x : Inquiry) (t : Moment) :=
  if !x.d.known.through t then (if possibleAt x t then Evidence.unknown else .no) else
  if !related x then .no else
  Evidence.conclude (x.d.comparable.options.bind fun i =>
    x.d.replaces.options.map fun j => (i,j)) fun z => z.1 && z.2

def Candidate (x : Inquiry) :=
  let b := x.c.debt
  let d := x.d
  b.debtor≠b.creditor ∧ covers x.c ⟨0,b.units⟩ x.miss=true ∧
    x.miss.earlier d.agreed=true ∧ x.signed=true ∧ d.source=b.key ∧ d.contract≠b.deal ∧
    d.victim=b.creditor ∧ d.seller≠d.victim ∧ d.seller≠b.debtor ∧ d.currency=x.unit ∧
    0<d.qty ∧ d.qty=b.units ∧ d.agreed.through d.known=true ∧ d.oldDeal=b.deal ∧
    d.before=b.object ∧ Injury.Replace.alike d.before d.product=true ∧
    covers x.c ⟨0,b.units⟩ d.agreed=true

theorem corresponds (x) : related x=true ↔ Candidate x := by
  have z : x.d.known.through x.d.known=true := by simp [Moment.through_iff]
  simp [related,Need.purchase,frame,z,Candidate,and_assoc]

theorem established (x t) : reason x t=.yes ↔
    x.d.known.through t=true ∧ Candidate x ∧ x.d.comparable=.yes ∧ x.d.replaces=.yes := by
  cases w : x.d.known.through t with
  | false => cases k : possibleAt x t <;> simp [reason,w,k]
  | true =>
    cases v : related x <;> simp [reason,w,←corresponds,v]
    cases x.d.comparable <;> cases x.d.replaces <;> decide

theorem expected (x t) (h : (reason x t).allows true=true) :
    Candidate {x with signed:=true} ∧ x.d.agreed.through t=true := by
  cases w : x.d.known.through t with
  | false =>
    cases u : possibleAt x t with
    | false => simp [reason,w,u,Evidence.allows] at h
    | true => exact ⟨(corresponds ..).mp ((Bool.and_eq_true ..).mp u).1,
        ((Bool.and_eq_true ..).mp u).2⟩
  | true =>
    have k : Candidate x := by
      rw [←corresponds]
      cases q : related x with
      | true => rfl
      | false => simp [reason,w,q,Evidence.allows] at h
    obtain ⟨_,_,_,s,_,_,_,_,_,_,_,_,d,_⟩ := show Candidate x from k
    constructor
    · simpa [←s] using k
    · simp only [Moment.through_iff] at d w ⊢
      omega

theorem temporal (x t) (h : (reason x t).allows true=true) :
    x.miss.earlier x.d.agreed=true ∧ x.d.agreed.through t=true := by
  obtain ⟨k,v⟩ := expected x t h
  exact ⟨k.2.2.1,v⟩

theorem delay (x t) (h : (reason x t).allows true=true) :
    ∀ i, i<x.c.debt.units →
      lateDebt x.c i x.miss=true ∧ lateDebt x.c i x.d.agreed=true := by
  obtain ⟨⟨_,m,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a⟩,_⟩ := expected x t h
  intro i b
  exact ⟨((allParts ..).mp m).2.2 i (Nat.zero_le i) b,
    ((allParts ..).mp a).2.2 i (Nat.zero_le i) b⟩

def documented (x : Inquiry) (t : Moment) :=
  reason x t==.yes && Need.refuses (frame x) t

def read (v : Inference) (x : Inquiry) (t : Moment) :=
  let e := reason x t
  let w := documented x t
  (e,w,e.options.map fun b => coverReading v b w)

theorem exercised (x t) : documented x t=true ↔
    reason x t=.yes ∧ Need.option (frame x) t=true ∧
    ∃ r, x.letter=some r ∧ reject .exclusion x.c ⟨0,x.c.debt.units⟩ x.d.agreed t r=true := by
  simp [documented,Need.action,frame,Need.title,Need.whenLost,and_assoc]

theorem across (v x t b w) : (b,w) ∈ (read v x t).2.2 ↔
    (reason x t).allows b=true ∧
    (w=true ↔ documented x t=true ∨ b=true ∧ v=.automatic) := by
  simp only [read,List.mem_map,coverReading,Prod.mk.injEq,coverEnds,Evidence.option_iff]
  cases w <;> cases b <;> cases v <;> cases documented x t <;> simp

theorem noPrediction (v x t r) (h : (true,r)∈(read v x t).2.2) :
    x.miss.earlier t=true ∧ x.d.agreed.through t=true := by
  obtain ⟨m,d⟩ := temporal x t ((across ..).mp h).1
  refine ⟨?_,d⟩
  simp [Moment.through_iff,Moment.earlier] at m d ⊢
  omega

theorem noLetter (x t) (p : x.letter=none) (s : reason x t=.yes) :
    read .indication x t=(.yes,false,[(true,false)]) ∧
    read .automatic x t=(.yes,false,[(true,true)]) := by
  have z : documented x t=false := by rw [←Bool.not_eq_true,exercised];simp [p]
  rw [read,read,s,z]
  exact ⟨rfl,rfl⟩

end Dogma.Redress.Release.Sign
