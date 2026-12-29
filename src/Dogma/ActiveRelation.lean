import Dogma.ActiveSingle
import Dogma.DefencePleading



set_option autoImplicit false
namespace Dogma.Plural.Active.Relation

structure GroundOf (α : Type) where
  duty : File
  debtor : Person
  creditors : List Person
  complete : Evidence
  content : α

structure Submission (α : Type) where
  against : Letter
  author : Person
  relation : GroundOf α

abbrev Objection (α : Type) := Item (Submission α)
variable {α : Type}

def relevant (a : FileAt) (e : Letter) (r : Objection α) (c : Moment) :=
  let g := r.what.relation
  active a.debt && external a.debt.file e.what.debtor e.what.creditor &&
    e.deal==a.debt.file.deal && e.what.key==a.debt.file.key &&
    r.deal==e.deal && r.uid != e.uid && r.what.against==e &&
    r.what.author==e.what.debtor && g.debtor==r.what.author && g.duty==a.debt.file &&
    e.time.earlier r.time && r.time.through c && !g.creditors.isEmpty &&
    Many.distinct g.creditors && g.creditors.all a.debt.file.group.holders.member

theorem details (a e) (r : Objection α) (c) :
    relevant a e r c=true ↔
      let g := r.what.relation
      active a.debt=true ∧ e.what.debtor∈a.debt.file.group.payers.ids ∧
      e.what.creditor∈a.debt.file.group.holders.ids ∧ e.deal=a.debt.file.deal ∧
      e.what.key=a.debt.file.key ∧ r.deal=e.deal ∧ r.uid≠e.uid ∧ r.what.against=e ∧
      r.what.author=e.what.debtor ∧ g.debtor=r.what.author ∧ g.duty=a.debt.file ∧
      e.time.earlier r.time=true ∧ r.time.through c=true ∧ g.creditors≠[] ∧
      Many.Distinct g.creditors ∧ ∀ p∈g.creditors,p∈a.debt.file.group.holders.ids := by
  have n (xs : List Person) : (!xs.isEmpty)=true ↔ xs≠[] := by cases xs <;> simp [List.isEmpty]
  simp [relevant,endpoints,n,Parties.member_iff,Many.distinct_iff,List.all_eq_true,and_assoc]

inductive Finding where
  | excluded
  | assess (v : Evidence)
  | missingParty
  | inconsistent
  deriving Repr, DecidableEq

def weigh (appraise : FileAt → Letter → α → Evidence) (a : FileAt) (e : Letter)
    (r : Objection α) (c : Moment) : Option Finding :=
  let g := r.what.relation
  if !relevant a e r c then none else
  if g.complete==.conflict then some .inconsistent else
  if e.what.creditor∈g.creditors then some (.assess (appraise a e g.content)) else
  if g.complete==.yes then some .excluded else some .missingParty

theorem judge (judgeFact : FileAt → Letter → α → Evidence) (a e r c z) :
    weigh judgeFact a e r c=some z ↔
      let g := r.what.relation
      relevant a e r c=true ∧
      ((g.complete=.conflict ∧ z=.inconsistent) ∨
       (g.complete≠.conflict ∧ e.what.creditor∈g.creditors ∧ z=.assess (judgeFact a e g.content)) ∨
       (g.complete=.yes ∧ e.what.creditor∉g.creditors ∧ z=.excluded) ∨
       ((g.complete=.unknown ∨ g.complete=.no) ∧ e.what.creditor∉g.creditors ∧ z=.missingParty)) := by
  by_cases m : e.what.creditor∈r.what.relation.creditors <;>
    cases t : relevant a e r c <;> cases g : r.what.relation.complete <;>
      simp [weigh,t,g,m] <;> exact eq_comm

theorem excluded (j : FileAt → Letter → α → Evidence) (a e r c) :
    weigh j a e r c=some .excluded ↔
      relevant a e r c=true ∧ r.what.relation.complete=.yes ∧
      e.what.creditor∉r.what.relation.creditors := by
  simp [judge]

theorem another {j : FileAt → Letter → α → Evidence} {a e r c}
    (h : weigh j a e r c=some .excluded) :
    ∃ p∈r.what.relation.creditors,p∈a.debt.file.group.holders.ids ∧ p≠e.what.creditor := by
  obtain ⟨g,_,i⟩ := (excluded ..).mp h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,k,_,m⟩ := (details ..).mp g
  cases w : r.what.relation.creditors with
  | nil => contradiction
  | cons p ps =>
    have s : p∈r.what.relation.creditors := w.symm ▸ List.Mem.head _
    exact ⟨p,.head _,m p s,fun y => i (y ▸ s)⟩

def merits (_a : FileAt) (e : Letter) (g : Defence.Pleading.Basis) :=
  if Defence.Pleading.personal e.what.debtor g then Defence.Pleading.proofAt e.time g else Evidence.no

end Dogma.Plural.Active.Relation
