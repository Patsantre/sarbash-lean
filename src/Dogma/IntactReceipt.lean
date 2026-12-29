import Dogma.SideReceiptAccount
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 8000000
namespace Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense distinct Unique)
open Inbox.Bases
open TwoReturns (main priorMarks Interpretation)



def collision (d : Dossier) (p : Integrated.Document) :=
  (journal d).filter (fun e => e.id==p.key || atEvent e==stampOf p)

def pairs (d : Dossier) :=
  d.prior.documents.bind fun p => (collision d p).map fun e => (p,e)

theorem pairs_iff (d p e) : (p,e) ∈ pairs d ↔ p ∈ d.prior.documents ∧
    e ∈ journal d ∧ (e.id=p.key ∨ atEvent e=stampOf p) := by
  simp [pairs, Joint.collect, List.mem_map, collision, List.mem_filter, and_assoc]
  constructor
  · rintro ⟨_,a,_,b,k,rfl,rfl⟩; exact ⟨a,b,k⟩
  · rintro ⟨a,b,k⟩; exact ⟨p,a,e,b,k,rfl,rfl⟩

def Check (d : Dossier) :=
  OneCut (actual d) d.packet ∧ Unique Integrated.Document.key d.prior.documents ∧
  ∀ p ∈ d.prior.documents, ∀ e ∈ journal d, e.id≠p.key ∧ atEvent e≠stampOf p

structure Audit where
  shared : Bool
  keys : Bool
  matchesAt : List (Integrated.Document × Life.Event)

def audit (d : Dossier) : Audit :=
  ⟨simultaneous (actual d) d.packet, distinct Integrated.Document.key d.prior.documents, pairs d⟩

def passes (a : Audit) := a.shared && a.keys && a.matchesAt.isEmpty

theorem clear_iff (d) : (pairs d).isEmpty=true ↔
    ∀ p ∈ d.prior.documents, ∀ e ∈ journal d, e.id≠p.key ∧ atEvent e≠stampOf p := by
  constructor
  · intro h p a e b
    have t : pairs d=[] := by cases v : pairs d <;> simp_all [List.isEmpty]
    have notBoth : ¬ (e.id=p.key ∨ atEvent e=stampOf p) := by
      intro k
      have m := (pairs_iff d p e).mpr ⟨a,b,k⟩
      rw [t] at m
      contradiction
    exact not_or.mp notBoth
  · intro f
    cases v : pairs d with
    | nil => rfl
    | cons x xs =>
      obtain ⟨p,e⟩ := x
      have mem : (p,e) ∈ pairs d := by rw [v]; exact .head _
      obtain ⟨a,b,r⟩ := (pairs_iff ..).mp mem
      exact (not_or.mpr (f p a e b) r).elim

theorem passes_iff (d) : passes (audit d)=true ↔ Check d := by
  simp only [passes,audit,Check,Bool.and_eq_true,clear_iff,simultaneous_iff,
    ReimbursementCost.distinct_iff,and_assoc]

structure Reading where
  report : Report
  timing : Audit

def read (i : Request) : Reading :=
  let a := audit i.file
  ⟨⟨inspect i,journal i.file,choose i,
    if passes a then (examine i).separateAmounts else []⟩,a⟩

theorem preserved (i) :
    (read i).report.original=inspect i ∧ (read i).report.events=journal i.file ∧
    (read i).report.obstacle=choose i ∧ (read i).timing=audit i.file :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem intact (i) (h : Check i.file) : (read i).report=examine i := by
  simp only [read,(passes_iff ..).mpr h,if_true]; rfl

theorem obstructed (i) (h : ¬ Check i.file) :
    (read i).report.separateAmounts=[] := by
  simp only [read,if_neg (mt (passes_iff ..).mp h)]

theorem amounts (i xs) : xs ∈ (read i).report.separateAmounts ↔
    Check i.file ∧ xs ∈ (examine i).separateAmounts := by
  by_cases h : Check i.file
  · simp [intact i h,h]
  · simp [obstructed i h,h]

end Dogma.Repeat.ReturnBeforeExpense.SurplusMap.Apart.Intact
