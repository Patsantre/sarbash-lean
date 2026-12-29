import Dogma.PaperTotal


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace Dogma.Repeat.ReturnBeforeExpense.PaperTotal
open Life Life.Ledger Mixed Revision Integrated Common Immediate Immediate.SeriesLink
open ReimbursementCost (Dossier actual comparison expense)

inductive Numbering where
  | reservedKey
  | actualClosing
  deriving Repr, DecidableEq



def closing (d : Dossier) (r : Cash) :=
  let i := comparison d
  (DerivedReturn.ground d.terms i.input.story.rules i.input.story.raw.events r.source).toOption

def actualClose (d : Dossier) (r : Cash) :=
  (closing d r).any (fun g => g.closing.id==r.settledBy) &&
  d.book.rows.any fun x => x.wire.id==r.settledBy && x.wire.source==r.source &&
    x.wire.way==.repeatRegress && decide ((journal d).filter (fun e => e.id==r.settledBy)=[x.actual])

def Closed (d : Dossier) (r : Cash) :=
  (∃ g, closing d r=some g ∧ g.closing.id=r.settledBy) ∧
  ∃ x ∈ d.book.rows, x.wire.id=r.settledBy ∧ x.wire.source=r.source ∧
    x.wire.way=.repeatRegress ∧ (journal d).filter (fun e => e.id==r.settledBy)=[x.actual]

theorem closing_iff (d r) : actualClose d r=true ↔ Closed d r := by
  cases e : closing d r <;> simp [actualClose,Closed,e,Option.any,List.any_eq_true,and_assoc]

def numbers (d : Dossier) : Numbering → Bool
  | .reservedKey => true
  | .actualClosing => d.prior.payouts.all (actualClose d)

def Numbers (d : Dossier) (v : Numbering) :=
  v=.actualClosing → ∀ r ∈ d.prior.payouts, Closed d r

theorem numbers_iff (d v) : numbers d v=true ↔ Numbers d v := by
  cases v <;> simp [numbers,Numbers,List.all_eq_true,closing_iff]

theorem dangling {d : Dossier} {r : Cash} (m : r ∈ d.prior.payouts)
    (missing : ∀ x ∈ d.book.rows, x.wire.id≠r.settledBy) :
    numbers d .actualClosing≠true := by
  intro ok
  obtain ⟨_,x,mx,k,_⟩ := (numbers_iff ..).mp ok rfl r m
  exact missing x mx k

def present (h : Common.History) (x : Document) :=
  h.file.documents.any fun y => y.filing==x.filing && y.valid .checkBalance

def visible (h : Common.History) (t : Award) :=
  h.e.act==.yes && present h t.last && t.prior.all (present h)

def Present (h : Common.History) (x : Document) :=
  ∃ y ∈ h.file.documents, y.filing=x.filing ∧ y.valid .checkBalance=true

def Visible (h : Common.History) (t : Award) :=
  h.e.act=.yes ∧ Present h t.last ∧ ∀ x, t.prior=some x → Present h x

theorem visible_iff (h t) : visible h t=true ↔ Visible h t := by
  cases e : t.prior <;>
    simp [visible,Visible,present,Present,List.any_eq_true,e,Option.all,and_assoc]

theorem earlier {h past r x} (m : Present (atRow h past r) x) :
    (stampOf x).earlier (atEvent r.event)=true := by
  obtain ⟨y,j,eq,_⟩ := m
  have z := (List.mem_filter.mp j).2
  change (Moment.mk y.filing.day y.filing.order).earlier (atEvent r.event)=true at z
  rw [eq] at z
  exact z



def elect (h : Common.History) (q : Plan) (t : Award) :=
  let p := h.pick q.election
  p==some .repeatRegress ||
    (p==none && (q.election==.fullDocument || q.election==.whenSilent) && visible h t)

def Elect (h : Common.History) (q : Plan) (t : Award) :=
  h.pick q.election=some .repeatRegress ∨
    (h.pick q.election=none ∧ (q.election=.fullDocument ∨ q.election=.whenSilent) ∧ Visible h t)

theorem elect_iff (h q t) : elect h q t=true ↔ Elect h q t := by
  simp only [elect,Elect,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,visible_iff,and_assoc]

def enabled (h : Common.History) (q : Plan) (p : Rights) (t : Award) :=
  t.source==h.e.claim.source && elect h q t && p.regress && h.cash.fromCreditor==0 &&
  h.file.received==h.actual.paid && decide (h.actual.paid≤h.e.claim.limit)

def Enabled (h : Common.History) (q : Plan) (p : Rights) (t : Award) :=
  t.source=h.e.claim.source ∧ Elect h q t ∧ p.regress=true ∧ h.cash.fromCreditor=0 ∧
  h.file.received=h.actual.paid ∧ h.actual.paid≤h.e.claim.limit

theorem enabled_iff (h q p t) : enabled h q p t=true ↔ Enabled h q p t := by
  simp only [enabled,Enabled,elect_iff,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc]



def accrual (h : Common.History) (v : FilingReview.Reading) (t : Award) : Except Outcome Nat :=
  if v=.filing1239 then
    if visible h t then .ok t.amount else .error .partialFiling
  else Common.event h.e.act h.file v h.e.claim.limit

def Accrued (h : Common.History) (v : FilingReview.Reading) (t : Award) (n : Nat) :=
  if v=.filing1239 then Visible h t ∧ t.amount=n
  else Cause h.file v h.e.claim.limit n

theorem accrual_iff (h v t n) : accrual h v t=.ok n ↔ Accrued h v t n := by
  by_cases e : v=.filing1239
  · cases k : visible h t <;> simp [accrual,e,Accrued,←visible_iff,k]
  · simp [accrual,e,Accrued,event_iff]

def decideAt (h : Common.History) (q : Plan) (p : Rights) (t : Award) :=
  if enabled h q p t then
    match accrual h q.trigger t with
    | .ok n => if h.returned≤n then
        Outcome.due h.e.claim.debtor h.file.creditor n (n-h.returned) else .incompatible
    | .error a => if h.returned=0 then a else .incompatible
  else .incompatible

def RightAt (h : Common.History) (q : Plan) (p : Rights) (t : Award) (a k n l : Nat) :=
  Enabled h q p t ∧ Accrued h q.trigger t n ∧ a=h.e.claim.debtor ∧
  k=h.file.creditor ∧ h.returned+l=n

theorem due_iff (h q p t a k n l) :
    decideAt h q p t=.due a k n l ↔ RightAt h q p t a k n l := by
  have no (x) (e : accrual h q.trigger t=.error x) : x≠.due a k n l := by
    unfold accrual at e
    split at e
    · split at e <;> cases e; exact nofun
    · intro he; rw [he] at e; exact errorNotDue _ _ _ _ a k n l e
  rw [RightAt,←enabled_iff,←accrual_iff,decideAt]
  split
  · next yes =>
    cases e : accrual h q.trigger t with
    | error x => simp only; split <;> simp [no x e]
    | ok m =>
      simp only [yes,true_and,Except.ok.injEq]
      split
      · simp only [Outcome.due.injEq]; constructor
        · rintro ⟨rfl,rfl,rfl,rfl⟩
          exact ⟨rfl,rfl,rfl,Nat.add_sub_of_le (by assumption)⟩
        · rintro ⟨rfl,rfl,rfl,eq⟩
          exact ⟨rfl,rfl,rfl,by rw [←eq,Nat.add_sub_cancel_left]⟩
      · next gt =>
        refine ⟨nofun,?_⟩
        rintro ⟨rfl,_,_,eq⟩
        exact False.elim (gt (eq ▸ Nat.le_add_right h.returned l))
  · next bad => simp [bad]

theorem threshold {h q p t a k n l} (e : RightAt h q p t a k n l)
    (cap : t.amount≤h.e.claim.limit) :
    n≤h.e.claim.limit ∧
    (q.trigger=.receipt1238 ∨ q.trigger=.fullReceipt ∨ q.trigger=.proportional →
      n≤h.file.received) ∧
    (h.file.received=0 → q.trigger=.filing1239 ∧ Visible h t ∧ n=t.amount) := by
  obtain ⟨⟨_,_,_,_,eq,le⟩,v,_,_,_⟩ := e
  cases k : q.trigger <;> simp [Accrued,Cause,k] at v ⊢
  · exact ⟨v.2 ▸ cap,fun _ => ⟨v.1,v.2.symm⟩⟩
  all_goals simp only [Money] at *; omega



def points (d : Dossier) (r : Cash) (t : Award) (l : Link) :=
  if d.question.plan.trigger=.filing1239 then
    l==.document t.last.key && (stampOf t.last).earlier (atEvent r.event)
  else match l with
    | .receipt i => names d r (.receipt i)
    | .document _ => false

def Points (d : Dossier) (r : Cash) (t : Award) (l : Link) :=
  if d.question.plan.trigger=.filing1239 then
    l=.document t.last.key ∧ (stampOf t.last).earlier (atEvent r.event)=true
  else ∃ i, l=.receipt i ∧ Names d r (.receipt i)

theorem points_iff (d r t l) : points d r t l=true ↔ Points d r t l := by
  cases l <;> by_cases e : d.question.plan.trigger=.filing1239 <;>
    simp [points,Points,e,names_iff]

def pin (d : Dossier) (ns : List Note) (past : List Cash) (r : Cash) (t : Award) :=
  let xs := ns.filter fun x => x.row.id==r.id
  (decide (old d past r=none) && decide (xs=[])) ||
    (early (old d past r) && reserved d r &&
      xs.any fun x => decide (xs=[x]) && x.row==r && points d r t x.link)

def Pin (d : Dossier) (ns : List Note) (past : List Cash) (r : Cash) (t : Award) :=
  let xs := ns.filter fun x => x.row.id==r.id
  (old d past r=none ∧ xs=[]) ∨
    ((old d past r=some .noReceipt ∨ ∃ n m, old d past r=some (.incomplete n m)) ∧
      reserved d r=true ∧ ∃ l, xs=[⟨r,l⟩] ∧ Points d r t l)

theorem pin_iff (d ns past r t) : pin d ns past r t=true ↔ Pin d ns past r t := by
  simp only [pin,Pin,Bool.or_eq_true,Bool.and_eq_true,early_iff,List.any_eq_true,
    decide_eq_true_eq,beq_iff_eq,points_iff,and_assoc]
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


def enough (r : Cash) : Outcome → Bool
  | .due a k _ l => a==r.payee && k==r.payer && decide (r.amount≤l)
  | _ => false

theorem enough_iff (r o) : enough r o=true ↔
    ∃ n l, o=.due r.payee r.payer n l ∧ r.amount≤l := by
  cases o <;> simp [enough,and_assoc]

def target (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry)
    (t : Award) (pre : List Cash) (r : Cash) :=
  let h := atRow a.history pre r
  let o := opening d pre h
  pin d ns pre r t && matchesCost (old d pre r) (priorExpense d r) &&
  h.file.received==priorExpense d r &&
  Pathway.named o d.packet.asOf (Pathway.initial o) (step r) &&
  enough r (decideAt h d.question.plan (right d w a) t)

def Target (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry)
    (t : Award) (pre : List Cash) (r : Cash) :=
  let h := atRow a.history pre r
  let o := opening d pre h
  Pin d ns pre r t ∧ matchesCost (old d pre r) (priorExpense d r)=true ∧
  h.file.received=priorExpense d r ∧
  Pathway.Identified o d.packet.asOf (Pathway.initial o) (step r) ∧
  ∃ n l, RightAt h d.question.plan (right d w a) t r.payee r.payer n l ∧ r.amount≤l

theorem target_iff (d ns w a t pre r) :
    target d ns w a t pre r=true ↔ Target d ns w a t pre r := by
  simp only [target,Target,Bool.and_eq_true,beq_iff_eq,pin_iff,Pathway.named_iff,
    enough_iff,due_iff,and_assoc]



def kind (v : FilingReview.Reading) : Link → Bool
  | .document _ => decide (v=.filing1239)
  | .receipt _ => decide (v≠.filing1239)

def rowOK (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry)
    (t : Award) (pre : List Cash) (r : Cash) :=
  if r.source=t.source then target d ns w a t pre r
  else (inspectRow d ns w pre r).pass &&
    (ns.filter (fun x => x.row.id==r.id)).all (fun x => kind d.question.plan.trigger x.link)

def RowOK (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry)
    (t : Award) (pre : List Cash) (r : Cash) :=
  if r.source=t.source then Target d ns w a t pre r
  else RowLaw d ns w pre r ∧
    ∀ x ∈ ns, x.row.id=r.id → kind d.question.plan.trigger x.link=true

theorem rowOK_iff (d ns w a t pre r) :
    rowOK d ns w a t pre r=true ↔ RowOK d ns w a t pre r := by
  unfold rowOK RowOK
  split <;> simp [row_iff,target_iff,List.all_eq_true,List.mem_filter]

def walk (d : Dossier) (ns : List Note) (w : Version) (a : Series.Entry)
    (t : Award) (pre : List Cash) : List Cash → Bool
  | [] => true
  | r::rs => rowOK d ns w a t pre r && walk d ns w a t (pre++[r]) rs

theorem walk_iff (d ns w a t pre rs) : walk d ns w a t pre rs=true ↔
    ∀ us r vs, rs=us++r::vs → RowOK d ns w a t (pre++us) r := by
  induction rs generalizing pre with
  | nil =>
    refine ⟨fun _ us r vs e => ?_,fun _ => rfl⟩
    cases us <;> contradiction
  | cons x xs ih =>
    rw [walk,Bool.and_eq_true,rowOK_iff,ih]
    constructor
    · rintro ⟨f,g⟩ (_|⟨y,us⟩) r vs e
      · cases e; simpa using f
      · obtain ⟨rfl,rest⟩ := List.cons.inj e
        simpa [List.append_assoc] using g us r vs rest
    · intro f
      refine ⟨by simpa using f [] x xs rfl,?_⟩
      intro us r vs e
      simpa [List.append_assoc] using f (x::us) r vs (by simp [e])

theorem posted {d ns w a t pre r} (ok : Target d ns w a t pre r) :
    let h := atRow a.history pre r
    let q := d.question.plan
    let p := right d w a
    (r.payer,r.payee)=(a.history.file.creditor,a.history.e.claim.debtor) ∧
    r.source=Series.origin a ∧ r.debt=a.history.e.second.debt ∧ 0<r.amount ∧
    h.file.received=priorExpense d r ∧
    ∃ n l, decideAt h q p t=.due r.payee r.payer n l ∧
      total r.source pre+l=n ∧ r.amount≤l ∧
      decideAt (Pathway.update h (step r)) q p t=.due r.payee r.payer n (l-r.amount) := by
  obtain ⟨_,_,cash,⟨_,_,_,debt,src,who,pos⟩,n,l,g,ok⟩ := ok
  obtain ⟨z,b,e,k,amt⟩ := g
  refine ⟨who,src,debt,pos,cash,n,l,(due_iff ..).mpr ⟨z,b,e,k,amt⟩,amt,ok,
    (due_iff ..).mpr ⟨z,b,e,k,?_⟩⟩
  change total r.source pre+r.amount+(l-r.amount)=n
  rw [Nat.add_assoc,Nat.add_sub_of_le ok]; exact amt

theorem beforeCash {d ns w a t pre r} (ok : Target d ns w a t pre r)
    (noneYet : old d pre r=some .noReceipt) (cap : t.amount≤a.history.e.claim.limit) :
    d.question.plan.trigger=.filing1239 ∧ priorExpense d r=0 ∧
    (stampOf t.last).earlier (atEvent r.event)=true ∧
    (∀ x, t.prior=some x → (stampOf x).earlier (atEvent r.event)=true) ∧
    (ns.filter fun x => x.row.id==r.id)=[⟨r,.document t.last.key⟩] ∧
    total r.source pre+r.amount≤t.amount := by
  obtain ⟨pn,matching,cash,_,n,l,g,le⟩ := ok
  simp [matchesCost,noneYet] at matching
  have ⟨v,vis,eq⟩ := (threshold g cap).2.2 (cash.trans matching)
  have id : (ns.filter fun x => x.row.id==r.id)=[⟨r,.document t.last.key⟩] := by
    rcases pn with ⟨e,_⟩ | ⟨_,_,k,index,pt⟩
    · rw [noneYet] at e;contradiction
    · rw [Points,if_pos v] at pt; rw [index,pt.1]
  exact ⟨v,matching,earlier vis.2.1,fun x m => earlier (vis.2.2 x m),id,
    Nat.le_trans (Nat.add_le_add_left le _) (Nat.le_of_eq (g.2.2.2.2.trans eq))⟩

end Dogma.Repeat.ReturnBeforeExpense.PaperTotal
