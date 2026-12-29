import Dogma.PromiseBook
import Dogma.SuretyInvoice




set_option autoImplicit false
namespace Dogma.Personal.Promise.Portfolio.Articles
open Obligations.Surety (Component Receipt received Debt)

structure Bill where
  file : File
  gross : Volume.Claim

def ref (x : Bill) := (x.file.debt.deal,x.file.debt.key)

def journal (f : Credit) (x : Bill) :=
  ((prior f).filter (fun r => r.deal==x.file.debt.deal)).map Item.what

def applied (f : Credit) (x : Bill) (c : Component) :=
  received (journal f x) f.cut.day (fun r => r.debt=x.file.debt.key && r.part=c)

def left (f : Credit) (x : Bill) (c : Component) :=
  Volume.net x.gross c-applied f x c

def parts : List Component := [.principal,.interest,.penalty,.damages,.courtCosts]

def consistent (f : Credit) (x : Bill) :=
  x.file.debt.conduct==.doAct && x.file.debt.object==.money f.currency &&
  decide (x.gross.price≤x.file.debt.units) &&
  parts.all (fun c => decide (applied f x c≤Volume.net x.gross c)) &&
  (prior f).all (fun e =>
    (e.deal,e.what.debt)!=ref x || x.file.born.through e.time)

theorem balance (f x) (h : consistent f x=true) (c) :
    applied f x c + left f x c = Volume.net x.gross c := by
  simp only [consistent,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have k := h.1.2 c (by cases c <;> simp [parts])
  unfold left
  omega

def pick (f : Credit) (x : Bill) (c : Component) : DebtBalance :=
  ⟨x.file,x.file.debt,f.currency,left f x c,c⟩

def piece (f : Credit) (x : Bill) (c : Component) := line f (pick f x c)

theorem piece_iff (f x c n) : piece f x c=n ↔
    (Within (setup f) (pick f x c) f.cut ∧ left f x c=n) ∨
    (¬Within (setup f) (pick f x c) f.cut ∧ n=0) := covered ..

def opened (f : Credit) (x : Bill) :=
  now (included f.deed (.series f.before f.later) [] [] f.signed x.file)
      f.signed f.cut x.file &&
  decide (f.deed.effectiveFrom≤f.cut.day) && f.deed.activeOn f.cut.day &&
  f.deed.selects x.file.debt.key x.file.debt.debtor x.file.debt.creditor

theorem shown (f x c) (h : consistent f x=true) (w : f.deed.check=.ok ()) :
    piece f x c=if opened f x && f.deed.covers c then left f x c else 0 := by
  simp only [consistent,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  have ok : Basis (pick f x c) := by
    intro e
    change c=Component.principal at e
    subst c
    exact ⟨h.1.1.1.1,h.1.1.1.2,Nat.le_trans (Nat.sub_le _ _) h.1.1.2⟩
  simp only [piece,line,eligible,prepare,setup,pick,w,opened,beq_self_eq_true, Bool.and_true,
    show decide (Basis ⟨x.file,x.file.debt,f.currency,left f x c,c⟩)=true from decide_eq_true ok]
  simp only [Bool.and_eq_true,and_assoc,and_left_comm,and_comm]



def project (f : Credit) (x : Bill) : Exposure :=
  {Volume.project x.gross with
    id:=x.file.debt.key, debtor:=x.file.debt.debtor, creditor:=x.file.debt.creditor
    overduePrincipal:=left f x .principal}

def items (f : Credit) (x : Bill) := parts.map (piece f x)
theorem previousDebt (f x) (h : consistent f x=true) (w : f.deed.check=.ok ())
    (o : opened f x=true) :
    (project f x).covered f.deed.covers f.cut.day (journal f x)=.ok (total (items f x)) := by
  simp only [items,parts,List.map,total,shown _ _ _ h w,o,Bool.true_and]
  simp [project,Volume.project,Debt.covered,left,Volume.net,applied,
    pure,bind,Except.pure,Except.bind,Nat.add_assoc]
end Dogma.Personal.Promise.Portfolio.Articles
