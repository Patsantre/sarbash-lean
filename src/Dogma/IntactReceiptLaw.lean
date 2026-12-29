import Dogma.IntactReceipt
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)



def Compatible (i : Request) (u : Side) (z : Integrated.Report) (v : Variant) :=
  Check i.file ∧ Admissible i u z v

theorem rows_iff (i u xs) :
    ((read i).report.obstacle=some u ∧ xs ∈ (read i).report.separateAmounts) ↔
    ∃ z v, Compatible i u z v ∧
      (display (portion i u.label.payment).file z v).entries=xs := by
  rw [amounts]
  change ((examine i).obstacle=some u ∧ _) ↔ _
  constructor
  · rintro ⟨a,h,b⟩
    obtain ⟨z,v,t,e⟩ := (results ..).mp ⟨a,b⟩
    exact ⟨z,v,⟨h,t⟩,e⟩
  · rintro ⟨z,v,⟨h,t⟩,e⟩
    obtain ⟨a,b⟩ := (results ..).mpr ⟨z,v,t,e⟩
    exact ⟨a,h,b⟩

theorem due (i u j a c n r) :
    ((read i).report.obstacle=some u ∧
      ∃ xs ∈ (read i).report.separateAmounts, ∃ x ∈ xs, x.source=j ∧ x.decision=.due a c n r) ↔
    ∃ z v, Compatible i u z v ∧
      ∃ x ∈ (v.result (portion i u.label.payment).file).items,
        x.event.source=j ∧ Right (portion i u.label.payment).file v x a c n r := by
  constructor
  · rintro ⟨k,xs,g,x,h,s,p⟩
    obtain ⟨t,y⟩ := (amounts ..).mp g
    obtain ⟨z,v,d,q⟩ := (claim_iff i u j a c n r).mp ⟨k,xs,y,x,h,s,p⟩
    exact ⟨z,v,⟨t,d⟩,q⟩
  · rintro ⟨z,v,⟨t,d⟩,x⟩
    obtain ⟨k,xs,h,b⟩ := (claim_iff i u j a c n r).mpr ⟨z,v,d,x⟩
    exact ⟨k,xs,(amounts ..).mpr ⟨t,h⟩,b⟩

theorem originalOrder {i xs} (h : xs ∈ (read i).report.separateAmounts) :
    OneCut (actual i.file) i.file.packet ∧
    ∀ p ∈ i.file.prior.documents, ∀ e ∈ (read i).report.events,
      e.id≠p.key ∧ atEvent e≠stampOf p :=
  ⟨((amounts ..).mp h).1.1,((amounts ..).mp h).1.2.2⟩

theorem stillHere {i u xs} (k : (read i).report.obstacle=some u)
    (h : xs ∈ (read i).report.separateAmounts) :
    (read i).report.original.strictAnswers=[] ∧
    (read i).report.original.checked=
      .error (.history (.primary (.recovery u.label.payment (.condition u.reason)))) ∧
    (u.reason=.unknown ∨ u.reason=.excluded) ∧
    ((read i).report.events.filter fun e => e.id==u.label.payment)=[u.receipt] ∧
    (∀ p ∈ i.file.prior.documents, u.receipt.id≠p.key ∧ atEvent u.receipt≠stampOf p) ∧
    (∀ x ∈ xs, x.source≠u.label.source ∧ x.source≠u.label.payment) := by
  obtain ⟨t,b⟩ := (amounts ..).mp h
  obtain ⟨r,j,f,_⟩ := limited i u xs k b
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,q,_,g,_⟩ := (choose_iff i u).mp k
  have mem : u.receipt ∈ (journal i.file).filter (fun e => e.id==u.label.payment) := by
    change u.receipt ∈ (examine i).events.filter _; rw [j]; exact .head _
  exact ⟨r,g,q,j,fun p a => t.2.2 p a u.receipt (List.mem_filter.mp mem).1,f⟩

theorem locked {i} (cut : ¬ OneCut (actual i.file) i.file.packet) :
    (read i).report.separateAmounts=[] :=
  obstructed i fun h => cut h.1

theorem collisionStops {i p e} (h : (p,e) ∈ (read i).timing.matchesAt) :
    (read i).report.separateAmounts=[] := by
  obtain ⟨a,b,k⟩ := (pairs_iff i.file p e).mp h
  exact obstructed i fun g => not_or.mpr (g.2.2 p a e b) k

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
