import Dogma.PromiseMarked
import Dogma.PromiseNatural
import Dogma.PromiseTitle
import Dogma.SecurityInKind




set_option autoImplicit false
namespace Dogma.Personal.WorkPromise
open Promise





structure Claim where
  debt : DebtBalance
  workDue : Moment
  caused : Evidence
  terms : Replacement.Attributes
  cut : Moment

def isWork : Object → Bool
  | .work _ => true
  | _ => false

theorem isWork_iff (o) : isWork o = true ↔ ∃ j, o = .work j := by
  cases o <;> simp [isWork]

def linked (c : Cover) (h : Claim) :=
  let b := h.debt.principal
  let i := c.guaranty
  contract i.formation && i.route == .solidary && i.id != b.key &&
    individual i c.words c.catalogue == some b &&
    b.basis == .agreement && b.conduct == .doAct && isWork b.object &&
    decide (0 < b.units) && h.debt.component == .damages && h.caused == .yes &&
    h.debt.file.born.through h.workDue &&
    h.debt.file.defaultAt.any (fun u => h.workDue.through u && u.through h.terms.due) &&
    h.terms.due.through h.cut



def Origin (c : Cover) (h : Claim) :=
  contract c.guaranty.formation = true ∧ c.guaranty.route = .solidary ∧
  c.guaranty.id ≠ h.debt.principal.key ∧
  candidates c.guaranty c.words c.catalogue = [h.debt.principal] ∧
  h.debt.principal.basis = .agreement ∧ h.debt.principal.conduct = .doAct ∧
  (∃ j, h.debt.principal.object = .work j) ∧ 0 < h.debt.principal.units ∧
  h.debt.component = .damages ∧ h.caused = .yes ∧
  h.debt.file.born.through h.workDue = true ∧
  (∃ u, h.debt.file.defaultAt = some u ∧ h.workDue.through u = true ∧
    u.through h.terms.due = true) ∧ h.terms.due.through h.cut = true

theorem linked_iff (c h) : linked c h = true ↔ Origin c h := by
  cases d : h.debt.file.defaultAt <;>
    simp [linked,Origin,d,unique,isWork_iff,Option.any,and_assoc]

def ask (c : Cover) (h : Claim) : Option Suit :=
  if linked c h then recover c h.debt h.cut else none


def ceiling (c : Cover) (h : Claim) :=
  min h.debt.due ((c.guaranty.totalPaymentLimit.map (· - c.spent)).getD h.debt.due)

def Requested (c : Cover) (h : Claim) (q : Suit) :=
  Origin c h ∧ Within c h.debt h.cut ∧ 0 < ceiling c h ∧
  q = ⟨c.guaranty.creditor,c.guaranty.surety,c.guaranty.id,h.debt.file.debt.key,
    .money h.debt.currency,ceiling c h⟩

theorem ask_iff (c h q) : ask c h = some q ↔ Requested c h q := by
  cases g : linked c h
  · have no : ¬ Origin c h := fun x => by rw [(linked_iff ..).mpr x] at g; contradiction
    simp [ask,g,Requested,no]
  · have yes := (linked_iff ..).mp g
    simp only [ask,g,if_true,recover_iff,Requested,yes,true_and]
    rfl

theorem prior {c h q} (ok : ask c h = some q) :
    Origin c h ∧ recover c h.debt h.cut = some q := by
  have a := (ask_iff ..).mp ok
  exact ⟨a.1,(recover_iff ..).mpr a.2⟩

theorem oneOrigin {c h q} (ok : ask c h = some q) :
    individual c.guaranty c.words c.catalogue = some h.debt.principal ∧
    h.debt.principal = h.debt.file.debt ∧
    h.debt.principal.debtor = c.guaranty.debtor ∧
    h.debt.principal.creditor = c.guaranty.creditor ∧
    (∃ j, h.debt.principal.object = .work j) ∧
    q.asset = .money h.debt.currency ∧ q.qty ≤ h.debt.due := by
  obtain ⟨⟨_,_,_,cat,_,_,work,_⟩,⟨_,_,_,_,_,eq,_,_,_,d,k,_⟩,_,rfl⟩ :=
    (ask_iff ..).mp ok
  exact ⟨(unique ..).mpr cat,eq,by rw [eq,d],by rw [eq,k],work,rfl,Nat.min_le_left ..⟩



theorem fixed {c h h' q q'} (a : ask c h = some q) (b : ask c h' = some q') :
    h.debt.principal = h'.debt.principal ∧ h.debt.file.debt = h'.debt.file.debt := by
  obtain ⟨i,e,_⟩ := oneOrigin a
  obtain ⟨j,f,_⟩ := oneOrigin b
  have same := Option.some.inj (i.symm.trans j)
  exact ⟨same,e.symm.trans (same.trans f)⟩



theorem usual {c h q} (ok : ask c h = some q) (n : Nat) :
    Natural.ordinary c h.debt.file h.cut n h.debt.currency (some h.debt.due) =
      .known (some q) := by
  obtain ⟨⟨_,_,_,_,_,_,⟨j,w⟩,_,part,_⟩,p⟩ := prior ok
  have eq := (oneOrigin ok).2.1
  rw [eq] at w
  have same : DebtBalance.mk h.debt.file h.debt.file.debt h.debt.currency
      h.debt.due .damages = h.debt := by rw [←eq,←part]
  simp only [Natural.ordinary,w,same,p]

end Dogma.Personal.WorkPromise
