import Dogma.MercyEventExtra




set_option autoImplicit false
namespace Dogma.MercyEvent.Earned
open Forfeit Forfeit.Law.File Forfeit.Law.File.Fine Forfeit.Court
open Forfeit.Court.Bench (Claim sameDemand subject)
open Obligations.Penalty (Tariff)

def net (t : Tariff) :=
  match t.totalCap with
  | none => t.fine
  | some n => min t.fine n

theorem price (t : Tariff) (z : t.dailyBps=0) (base : Nat) :
    t.scaledAt base = net t * 10000 ∧ net t ≤ t.fine := by
  cases c : t.totalCap <;> simp [net,c,Tariff.scaledAt,z,Option.elim] <;> omega

def row (c : Claim) (r : Row) : Option Nat := do
  let q ← present c.page r
  let t := q.title.chosen.tariff
  if sameDemand c q && t.dailyBps==0 && decide (0 < net t) &&
      status .business .text q.title c.page.incident c.page.asOf == .yes
  then some (net t) else none

def Owes (c : Claim) (r : Row) (n : Nat) :=
  ∃ q, present c.page r = some q ∧
    (c.principal=c.page.calendar.debt ∧ c.missed=c.page.calendar.due ∧
     c.penalty≠c.principal.key ∧ c.original=q.title.chosen.tariff.fine ∧
     c.origin=q.title.chosen.origin) ∧ q.title.chosen.tariff.dailyBps=0 ∧
    0<n ∧ Redress.Fault.liable (Redress.Fault.resolve .business .text
      c.page.incident.file c.page.asOf)=.yes ∧ net q.title.chosen.tariff=n

theorem row_iff (c r n) : row c r=some n ↔ Owes c r n := by
  cases h : present c.page r with
  | none => simp [row,Owes,h]
  | some q =>
    have ok := (applies_iff ..).mpr ((printed ..).mp h).2.2.2
    simp only [row,Owes,h,bind,Option.bind,Defects.if_result,Bool.and_eq_true,
      beq_iff_eq,decide_eq_true_eq,Bench.identified,subject,status,ok,if_true,
      Option.some.injEq,exists_eq_left,exists_eq_left',and_assoc]
    constructor <;> rintro ⟨a,b,d,e,f,g,i,j,rfl⟩ <;> exact ⟨a,b,d,e,f,g,i,j,rfl⟩

def unanimousValue (f : Row → Option Nat) : List Row → Option Nat
  | [] => none
  | r::rs => do
    let n ← f r
    if rs.all (fun t => f t == some n) then some n else none

theorem common (f rs n) :
    unanimousValue f rs=some n ↔ rs ≠ [] ∧ ∀ r ∈ rs, f r=some n := by
  cases rs with
  | nil => simp [unanimousValue]
  | cons r rs =>
    cases h : f r with
    | none => simp [unanimousValue,h]
    | some k =>
      simp only [unanimousValue,h,bind,Option.bind,Defects.if_result,List.all_eq_true,
        beq_iff_eq,Option.some.injEq,List.forall_mem_cons]
      constructor
      · rintro ⟨g,rfl⟩
        exact ⟨by simp,rfl,g⟩
      · rintro ⟨_,rfl,g⟩
        exact ⟨g,rfl⟩

def amount (c : Claim) :=
  if c.page.papers.active.earlier c.missed && triggered c.page
  then unanimousValue (row c) (fileRows c.page) else none

def Accrued (c : Claim) (n : Nat) :=
  c.page.papers.active.earlier c.missed=true ∧ triggered c.page=true ∧
    fileRows c.page ≠ [] ∧ ∀ r ∈ fileRows c.page, Owes c r n

theorem amount_iff (c n) : amount c=some n ↔ Accrued c n := by
  simp only [amount,Accrued,Defects.if_result,Bool.and_eq_true,common,row_iff,and_assoc]

theorem value (c n) (h : Accrued c n) :
    0 < n ∧ n ≤ c.original ∧ ∀ r ∈ fileRows c.page, ∃ q, present c.page r=some q ∧
    q.title.chosen.tariff.scaledAt c.page.incident.base = n * 10000 := by
  obtain ⟨_,_,ne,e⟩ := h
  have ex : ∃ r, r ∈ fileRows c.page := by
    cases u : fileRows c.page with
    | nil => contradiction
    | cons r rs => exact ⟨r,List.mem_cons_self ..⟩
  obtain ⟨r,m⟩ := ex
  obtain ⟨q,_,d,z,p,_,a⟩ := e r m
  have j := (price _ z 0).2
  refine ⟨p,by rw [d.2.2.2.1,← a]; exact j,?_⟩
  intro t k
  obtain ⟨u,v,_,w,_,_,g⟩ := e t k
  exact ⟨u,v,by rw [←g];exact (price _ w _).1⟩
end Dogma.MercyEvent.Earned
