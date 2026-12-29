import Dogma.ReimbursementCostRights
import Dogma.ReadingSteps




set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
namespace Dogma.Repeat.ReturnBeforeExpense
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison countBy expense debitOf)
abbrev Cash := DerivedReturn.Payout
abbrev Item := ReturnToDebtor.View



def basis (d : Dossier) : Dossier :=
  {d with prior:={d.prior with payouts:=[]}}

def total (j : EventId) := countBy DerivedReturn.Payout.source DerivedReturn.Payout.amount j
def back (d : Dossier) (j : EventId) := total j d.prior.payouts
def journal (d : Dossier) := DerivedReturn.weave (actual d).input.story.raw.events d.prior.payouts

theorem intact (d : Dossier) :
    (actual (basis d))={actual d with payouts:=[]} ∧
    comparison (basis d)={comparison d with payouts:=[]} ∧
    (actual d).payouts=d.prior.payouts ∧ (actual d).documents=d.prior.documents ∧
    (actual d).input.story.raw.events=d.events++d.book.rows.map ReimbursementCost.Payment.actual ∧
    (comparison (basis d)).base.offers=d.prior.base.offers := by
  repeat' first | apply And.intro | rfl

theorem total_append (j xs ys) : total j (xs++ys)=total j xs + total j ys :=
  ReimbursementCost.count_append ..

theorem oneMore (j xs) (r : Cash) :
    total j (xs++[r])=total j xs + if r.source=j then r.amount else 0 := by
  rw [total_append]; simp [total,countBy]




inductive Link where
  | document (key : Nat)
  | receipt (key : Nat)
  deriving DecidableEq, Repr

structure Note where
  row : Cash
  link : Link
  deriving DecidableEq, Repr

def names (d : Dossier) (r : Cash) : Link → Bool
  | .document key => d.prior.documents.any fun x =>
    x.key==key && x.filing.source==r.source && x.filing.byWhom==d.terms.surety &&
    x.filing.against==r.payee && (stampOf x).earlier (atEvent r.event) &&
    d.events.any fun e => e.id==r.source && ReimbursementCost.face d.terms e==x.filing.amount
  | .receipt key => d.book.rows.any fun x =>
    x.wire.id==key && x.wire.source==r.source && x.wire.way==.repeatRegress &&
    x.time.earlier (atEvent r.event)

def Names (d : Dossier) (r : Cash) : Link → Prop
  | .document key => ∃ x ∈ d.prior.documents, x.key=key ∧ x.filing.source=r.source ∧
    x.filing.byWhom=d.terms.surety ∧ x.filing.against=r.payee ∧
    (stampOf x).earlier (atEvent r.event)=true ∧
    ∃ e ∈ d.events, e.id=r.source ∧ ReimbursementCost.face d.terms e=x.filing.amount
  | .receipt key => ∃ x ∈ d.book.rows, x.wire.id=key ∧ x.wire.source=r.source ∧
    x.wire.way=.repeatRegress ∧ x.time.earlier (atEvent r.event)=true

theorem names_iff (d r l) : names d r l=true ↔ Names d r l := by
  cases l <;> simp [names,Names,List.any_eq_true,and_assoc]




def reserved (d : Dossier) (r : Cash) :=
  let i := comparison d
  let es := i.input.story.raw.events
  let n := r.settledBy
  (d.prior.documents.all fun x => x.key != n) &&
  (d.prior.payouts.all fun x => x.id != n && (x.settledBy != n || x.source==r.source)) &&
  decide (n ∉ Pathway.mentioned es) && decide (n ∉ Pathway.linked i.input.story.rules.link) &&
  (es.all fun e => e.id != n ||
    (before r.event e &&
      match DerivedReturn.ground d.terms i.input.story.rules es r.source with
      | .ok g => g.closing==e
      | _ => false))

def old (d : Dossier) (past : List Cash) (r : Cash) :=
  let i := comparison d
  DerivedReturn.permit d.terms i.input.story.rules i.input.story.raw.events past r

def early : Option DerivedReturn.Fault → Bool
  | some .noReceipt | some (.incomplete ..) => true
  | _ => false

def pinned (d : Dossier) (ns : List Note) (past : List Cash) (r : Cash) :=
  let v := old d past r
  let xs := ns.filter fun x => x.row.id==r.id
  (v.isNone && xs.isEmpty) ||
    (early v && reserved d r &&
      xs.any fun x => decide (xs=[x]) && x.row==r && names d r x.link)

def Linked (d : Dossier) (ns : List Note) (past : List Cash) (r : Cash) :=
  let xs := ns.filter fun x => x.row.id==r.id
  (old d past r=none ∧ xs=[]) ∨
    ((old d past r=some .noReceipt ∨ ∃ n m, old d past r=some (.incomplete n m)) ∧
      reserved d r=true ∧ ∃ l, xs=[⟨r,l⟩] ∧ Names d r l)

theorem early_iff (v) : early v=true ↔ v=some .noReceipt ∨ ∃ n m, v=some (.incomplete n m) := by
  cases v with
  | none => simp [early]
  | some x => cases x <;> simp [early]

theorem pinned_iff (d ns past r) : pinned d ns past r=true ↔ Linked d ns past r := by
  have empty (xs : List Note) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  have absent (v : Option DerivedReturn.Fault) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [pinned,Linked,Bool.or_eq_true,Bool.and_eq_true,early_iff,empty,absent,
    List.any_eq_true,decide_eq_true_eq,beq_iff_eq,names_iff,and_assoc]
  apply or_congr_right
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · rintro ⟨⟨a,l⟩,_,e,h,f⟩
    change a=r at h
    subst a
    exact ⟨l,e,f⟩
  · rintro ⟨l,e,f⟩
    exact ⟨⟨r,l⟩,by rw [e];simp,e,rfl,f⟩




def step (r : Cash) : Pathway.Step :=
  ⟨r.id,r.debt,r.source,atEvent r.event,r.payer,r.payee,.restore,r.amount⟩

def atRow (h : Common.History) (past : List Cash) (r : Cash) : Common.History :=
  let rs := h.file.receipts.filter fun a => before a.event r.event
  let ds := h.file.documents.filter fun x =>
    (Moment.mk x.filing.day x.filing.order).earlier (atEvent r.event)
  let f := {h.file with receipts:=rs,documents:=ds}
  let ms := rs.map FilingReview.Receipt.mark
  {h with
    file:=f,e:={h.e with act:=submitted (h.e.act==.no) f},
    recorded:=if ms.isEmpty then none else h.recorded,
    actual:={h.actual with payments:=ms,paid:=FilingReview.totalPaid rs},
    returned:=total r.source past}

def priorExpense (d : Dossier) (r : Cash) :=
  countBy (fun a => a.wire.source) (debitOf d.book) r.source
    (d.book.rows.filter fun a => before a.actual r.event)

def opening (d : Dossier) (past : List Cash) (h : Common.History) : Pathway.Opening :=
  let i := actual d
  let es := i.input.story.raw.events
  ⟨h,es.map Life.Event.id ++ past.map DerivedReturn.Payout.id ++
    i.documents.map Integrated.Document.key ++ Pathway.mentioned es ++
    Pathway.linked i.input.story.rules.link⟩

def transact (d : Dossier) (past : List Cash) (r : Cash) (h : Common.History) (p : Rights) :=
  let b := opening d past (atRow h past r)
  Pathway.move b d.packet.asOf d.question.plan p (Pathway.initial b) (step r)

def CanPay (d : Dossier) (past : List Cash) (r : Cash) (h : Common.History) (p : Rights) :=
  let b := opening d past (atRow h past r)
  Pathway.Identified b d.packet.asOf (Pathway.initial b) (step r) ∧
    ∃ n left, Supported b.history d.question.plan p r.payee r.payer n left ∧ r.amount≤left



theorem subtract (h : Common.History) (q : Plan) (p : Rights) (r : Cash) (a k n l)
    (g : Supported h q p a k n l) (ok : r.amount≤l) :
    Supported (Pathway.update h (step r)) q p a k n (l-r.amount) ∧
    Pathway.Safe (Pathway.update h (step r)) := by
  obtain ⟨el,t,reg,v,f,c,d,e,z⟩ := g
  have ⟨_,direct,cash,bound⟩ := (ReturnToDebtor.cashOnly h p).mp ⟨t,reg,v⟩
  have le : n≤h.e.claim.limit := by
    cases m : q.trigger <;> rw [m] at c <;> simp only [Cause] at c
    · exact Nat.le_of_eq c.1
    · exact Nat.le_of_eq c.1
    · exact Nat.le_trans (Nat.le_of_eq (c.2.trans cash)) bound
    · exact Nat.le_of_eq c.2
    · exact Nat.le_of_eq c.2.2
  change Supported {h with returned:=h.returned+r.amount} q p a k n (l-r.amount) ∧ _
  refine ⟨⟨el,t,reg,v,f,c,d,e,?_⟩,bound,?_⟩
  · change h.returned+r.amount+(l-r.amount)=n
    rw [Nat.add_assoc, Nat.add_sub_of_le ok,z]
  · change h.cash.fromCreditor+(h.returned+r.amount)≤h.e.claim.limit
    rw [direct,Nat.zero_add]
    exact Nat.le_trans (Nat.add_le_add_left ok _) (Nat.le_trans (Nat.le_of_eq z) le)

theorem transact_iff (d past r h p) :
    (∃ y, transact d past r h p=.ok y) ↔ CanPay d past r h p := by
  let b := opening d past (atRow h past r)
  let x := Pathway.initial b
  unfold transact CanPay
  dsimp only
  constructor
  · rintro ⟨y,a⟩
    obtain ⟨id,auth,_⟩ := (Pathway.move_iff ..).mp a
    have parties : (r.payer,r.payee)=(b.history.file.creditor,b.history.e.claim.debtor) :=
      id.2.2.2.2.2.1
    obtain ⟨f,g⟩ := Prod.mk.inj parties
    change ∃ u v n l, Supported b.history d.question.plan p u v n l ∧ r.amount≤l at auth
    obtain ⟨u,v,n,l,z,ok⟩ := auth
    have eu : u=r.payee := z.2.2.2.2.2.2.1.trans g.symm
    have ev : v=r.payer := z.2.2.2.2.2.2.2.1.trans f.symm
    subst u v
    exact ⟨id,n,l,z,ok⟩
  · rintro ⟨id,n,l,g,ok⟩
    have ⟨post,safe⟩ := subtract b.history d.question.plan p r _ _ _ _ g ok
    refine ⟨Pathway.next x (step r),(Pathway.move_iff ..).mpr
      ⟨id,?_,safe,?_,rfl⟩⟩
    · exact ⟨r.payee,r.payer,n,l,g,ok⟩
    · exact fun bad => by cases ((Common.assess_iff ..).mpr post).symm.trans bad

end Dogma.Repeat.ReturnBeforeExpense
