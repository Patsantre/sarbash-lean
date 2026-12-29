import Dogma.ReturnBeforeExpenseBalance




set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Dogma.Repeat.ReturnBeforeExpense.PaperTotal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense)



inductive Relation where
  | addition (offset : Nat)
  | correction
  | duplicate
  | unknown
  | conflict
  deriving Repr, DecidableEq

inductive Measure where
  | combined
  | withinOne (key : Nat)
  deriving Repr, DecidableEq

structure Pairing where
  source : EventId
  first : Document
  second : Document
  relation : Relation
  measure : Measure
  deriving Repr, DecidableEq



structure Award where
  source : EventId
  last : Document
  prior : Option Document
  amount : Nat
  deriving Repr, DecidableEq

inductive Finding where
  | admitted (a : Award)
  | shortBy (gap : Nat)
  | excess (extra : Nat)
  | uncertain
  | collision
  | changed (current : Nat)
  | repetition (current : Nat)
  | wrongKey
  deriving Repr, DecidableEq

def unit (j : EventId) (x : Document) : Award := ⟨j,x,none,x.filing.amount⟩
def both (b : Pairing) : Award :=
  ⟨b.source,b.second,some b.first,b.first.filing.amount+b.second.filing.amount⟩

def singleKey (b : Pairing) (x : Document) (k : Nat) :=
  if k=x.key then Finding.admitted (unit b.source x) else .wrongKey

def weigh (b : Pairing) (limit : Nat) : Finding :=
  let a := b.first.filing.amount
  let c := b.second.filing.amount
  match b.relation with
  | .unknown => .uncertain
  | .conflict => .collision
  | .duplicate =>
    if a≠c then .collision else
    match b.measure with
    | .combined => .repetition a
    | .withinOne k => singleKey b b.first k
  | .correction =>
    match b.measure with
    | .combined => .changed c
    | .withinOne k => singleKey b b.second k
  | .addition off =>
    if off≠a then .collision else
    match b.measure with
    | .combined =>
      if a+c<limit then .shortBy (limit-(a+c))
      else if limit<a+c then .excess (a+c-limit)
      else .admitted (both b)
    | .withinOne k =>
      if k=b.first.key then .admitted (unit b.source b.first)
      else singleKey b b.second k


def Measured (b : Pairing) (limit : Nat) (t : Award) : Prop :=
  match b.measure with
  | .combined =>
    b.relation=Relation.addition b.first.filing.amount ∧
    b.first.filing.amount+b.second.filing.amount=limit ∧ t=both b
  | .withinOne k =>
    (k=b.first.key ∧
      (b.relation=Relation.addition b.first.filing.amount ∨
       (b.relation=Relation.duplicate ∧ b.first.filing.amount=b.second.filing.amount)) ∧
      t=unit b.source b.first) ∨
    (k=b.second.key ∧ (b.relation=Relation.addition b.first.filing.amount ∨ b.relation=Relation.correction) ∧
      t=unit b.source b.second)

theorem measured_iff (b : Pairing) (limit : Nat) (t : Award)
    (ne : b.first.key≠b.second.key) :
    weigh b limit=.admitted t ↔ Measured b limit t := by
  cases r : b.relation <;> cases m : b.measure <;>
    simp only [weigh,Measured,r,m,singleKey] <;>
    repeat' first | split | apply Iff.rfl
  all_goals simp_all [eq_comm]
  · intro e; exact False.elim (Nat.ne_of_lt (by assumption) e.symm)
  · intro e; exact False.elim (Nat.ne_of_lt (by assumption) e)
  · intro _; exact Nat.le_antisymm (by assumption) (by assumption)



def indexed (d : Dossier) (h : Common.History) (x : Document) :=
  decide (d.prior.documents.filter (fun y => y.key==x.key)=[x]) &&
  x.filing.source==h.e.claim.source && x.filing.byWhom==d.terms.surety &&
  x.filing.against==d.terms.original && decide (0<x.filing.amount ∧ x.filing.amount≤h.e.claim.limit) &&
  (stampOf x).through d.packet.asOf &&
  (journal d).all (fun e => e.id != x.key && atEvent e != stampOf x) &&
  h.file.documents.any fun v => v.filing==x.filing && v.valid .checkBalance

def Indexed (d : Dossier) (h : Common.History) (x : Document) :=
  d.prior.documents.filter (fun y => y.key==x.key)=[x] ∧
  x.filing.source=h.e.claim.source ∧ x.filing.byWhom=d.terms.surety ∧
  x.filing.against=d.terms.original ∧ 0<x.filing.amount ∧ x.filing.amount≤h.e.claim.limit ∧
  (stampOf x).through d.packet.asOf=true ∧
  (∀ e ∈ journal d, e.id≠x.key ∧ atEvent e≠stampOf x) ∧
  ∃ v ∈ h.file.documents, v.filing=x.filing ∧ v.valid .checkBalance=true

theorem indexed_iff (d h x) : indexed d h x=true ↔ Indexed d h x := by
  simp only [indexed,Indexed,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
    decide_eq_true_eq,beq_iff_eq,bne_iff_ne,and_assoc]

def onSource (d : Dossier) (j : EventId) :=
  d.prior.documents.filter fun x => x.filing.source==j




def openAtFirst (d : Dossier) (b : Pairing) :=
  if b.measure=.combined ∧ b.relation=.addition b.first.filing.amount then
    d.book.rows.all fun r => r.wire.source != b.source || (stampOf b.first).earlier r.time
  else true

def OpenAtFirst (d : Dossier) (b : Pairing) :=
  b.measure=.combined → b.relation=.addition b.first.filing.amount →
  ∀ r ∈ d.book.rows, r.wire.source=b.source → (stampOf b.first).earlier r.time=true

theorem openAtFirst_iff (d b) : openAtFirst d b=true ↔ OpenAtFirst d b := by
  unfold openAtFirst OpenAtFirst
  split
  · next yes =>
    simp only [yes.1,yes.2,forall_const,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
    constructor
    · exact fun g r j k => (g r j).resolve_left (fun ne => ne k)
    · intro g r j
      by_cases k : r.wire.source=b.source
      · exact Or.inr (g r j k)
      · exact Or.inl k
  · next no =>
    exact ⟨fun _ m a => False.elim (no ⟨m,a⟩),fun _ => rfl⟩

def checkPair (d : Dossier) (h : Common.History) (b : Pairing) :=
  b.source==h.e.claim.source && h.e.act==.yes &&
  b.first.key != b.second.key && (stampOf b.first).earlier (stampOf b.second) &&
  indexed d h b.first && indexed d h b.second &&
  decide (onSource d b.source=[b.first,b.second] ∨ onSource d b.source=[b.second,b.first]) && openAtFirst d b

def Checked (d : Dossier) (h : Common.History) (b : Pairing) :=
  b.source=h.e.claim.source ∧ h.e.act=.yes ∧
  b.first.key≠b.second.key ∧ (stampOf b.first).earlier (stampOf b.second)=true ∧
  Indexed d h b.first ∧ Indexed d h b.second ∧
  (onSource d b.source=[b.first,b.second] ∨ onSource d b.source=[b.second,b.first]) ∧ OpenAtFirst d b

theorem pair_iff (d h b) : checkPair d h b=true ↔ Checked d h b := by
  simp only [checkPair,Checked,openAtFirst_iff,indexed_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,and_assoc]

def diagnose (d : Dossier) (h : Common.History) (b : Pairing) :=
  if checkPair d h b then weigh b h.e.claim.limit else .collision

theorem diagnose_iff (d h b t) : diagnose d h b=.admitted t ↔
    Checked d h b ∧ Measured b h.e.claim.limit t := by
  rw [diagnose,←pair_iff]
  split
  · next ok => simp only [ok,true_and,measured_iff b _ _ ((pair_iff ..).mp ok).2.2.1]
  · next bad => simp [bad]

theorem combined_iff (d h b t) (choice : b.measure=.combined) :
    diagnose d h b=.admitted t ↔ Checked d h b ∧
      b.relation=Relation.addition b.first.filing.amount ∧
      b.first.filing.amount+b.second.filing.amount=h.e.claim.limit ∧ t=both b := by
  rw [diagnose_iff,Measured,choice]

theorem noMerge {d h b t} (m : b.measure=.combined)
    (e : b.relation≠.addition b.first.filing.amount) :
    diagnose d h b≠.admitted t := fun k => e ((combined_iff d h b t m).mp k).2.1

theorem bounds {d h b t} (e : diagnose d h b=.admitted t) :
    t.source=h.e.claim.source ∧ 0<t.amount ∧ t.amount≤h.e.claim.limit ∧
    Indexed d h t.last := by
  obtain ⟨⟨src,_,_,_,x,y,_⟩,v⟩ := (diagnose_iff ..).mp e
  have xp := x.2.2.2.2.1
  have yp := y.2.2.2.2.1
  cases m : b.measure <;> rw [Measured,m] at v
  · obtain ⟨_,eq,rfl⟩ := v
    exact ⟨src,Nat.add_pos_left xp _,Nat.le_of_eq eq,y⟩
  · rcases v with ⟨_,_,rfl⟩|⟨_,_,rfl⟩
    · exact ⟨src,xp,x.2.2.2.2.2.1,x⟩
    · exact ⟨src,yp,y.2.2.2.2.2.1,y⟩

end Dogma.Repeat.ReturnBeforeExpense.PaperTotal
