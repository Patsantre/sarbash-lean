import Dogma.AuthorityPool

set_option autoImplicit false

namespace Dogma.Cession.SecondDisposition
open AuthorityThen Holder.Document





structure Offer where
  file : Exchange.File
  sale : Sale

abbrev Offer.doc (x : Offer) := x.sale.doc

structure View where
  cut : Moment
  known : Moment



def bound (x : Offer) (v : View) :=
  let f := x.file
  let d := x.doc
  v.cut.through v.known && Exchange.valid f v.cut [] &&
  f.right == d.right && {f.m with date := d.m.date} == d.m &&
  f.m.date.through d.m.date && d.exchange.title.source == d.m.id &&
  d.exchange.title.basis == .agreement && Holder.describes d.right d.m d.exchange &&
  (Exchange.term f).map Exchange.Term.bond == some d.exchange.price

def Bound (x : Offer) (v : View) : Prop :=
  let f := x.file
  let d := x.doc
  v.cut.through v.known = true ∧ Exchange.Formed f v.cut ∧
  f.right = d.right ∧ {f.m with date := d.m.date} = d.m ∧
  f.m.date.through d.m.date = true ∧ d.exchange.title.source = d.m.id ∧
  d.exchange.title.basis = .agreement ∧ Holder.describes d.right d.m d.exchange = true ∧
  ∃ p, Exchange.term f = some p ∧ p.bond = d.exchange.price ∧
    0 < p.bond.units ∧ f.m.date.through p.due = true

theorem bound_iff (x v) : bound x v = true ↔ Bound x v := by
  cases e : Exchange.term x.file <;>
    simp [bound, Bound, Exchange.valid, Exchange.formed_iff, e, Exchange.entries,
      volume, Trace.ordered, and_assoc]
  simp [and_assoc, and_left_comm, and_comm]

def duty (x : Offer) (v : View) : Option Bond :=
  if bound x v then some x.doc.exchange.title else none

theorem duty_iff (x v b) :
    duty x v = some b ↔ Bound x v ∧ b = x.doc.exchange.title := by
  cases e : bound x v <;> simp [duty, ← bound_iff, e, eq_comm]

theorem parties {x v b} (h : duty x v = some b) :
    b.debtor = x.doc.m.old ∧ b.creditor = x.doc.m.next ∧
    b.object = .right x.doc.right.b.key ∧ b.units = x.doc.right.b.units ∧
    b.deal ≠ x.doc.right.b.deal := by
  obtain ⟨⟨_,_,_,_,_,_,_,d,_⟩,rfl⟩ := (duty_iff ..).mp h
  simp only [Holder.describes, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, and_assoc] at d
  obtain ⟨_,_,_,a,_,b,c,_,_,_,e,f,_⟩ := d
  exact ⟨b,c,e,f,a⟩

def due (x : Offer) (v : View) := bound x v && x.doc.m.date.through v.cut

def attempted (x : Offer) (v : View) :=
  due x v && both x.doc v.known x.sale.proofs == .yes &&
    Votes.features x.doc.right x.doc.m x.doc.right.b.units x.sale.votes

def Attempt (x : Offer) (v : View) :=
  Bound x v ∧ x.doc.m.date.through v.cut = true ∧
  Signed x.doc .assignor v.known x.sale.proofs ∧ Signed x.doc .assignee v.known x.sale.proofs ∧
  Votes.Permitted x.doc.right x.doc.m x.doc.right.b.units x.sale.votes

theorem attempted_iff (x v) : attempted x v = true ↔ Attempt x v := by
  simp [attempted, due, Attempt, bound_iff, exactPair, signed_iff, Votes.features_iff, and_assoc]



def reports (d : Draft) (k : Moment) (rs : List Roll) : Evidence :=
  match rs.any (fun r => power d r k == some true),
        rs.any (fun r => power d r k == some false) with
  | true, true => .conflict
  | true, false => .yes
  | false, true => .no
  | false, false => .unknown

def ForPower (d : Draft) (k : Moment) (rs : List Roll) :=
  ∃ r ∈ rs, Covers d r k ∧ Active d r

def AgainstPower (d : Draft) (k : Moment) (rs : List Roll) :=
  ∃ r ∈ rs, Covers d r k ∧ ¬ Active d r

theorem reports_iff (d k rs e) :
    reports d k rs = e ↔
    match e with
    | .yes => ForPower d k rs ∧ ¬ AgainstPower d k rs
    | .no => AgainstPower d k rs ∧ ¬ ForPower d k rs
    | .conflict => ForPower d k rs ∧ AgainstPower d k rs
    | .unknown => ¬ ForPower d k rs ∧ ¬ AgainstPower d k rs := by
  have yes : rs.any (fun r => power d r k == some true) = true ↔ ForPower d k rs := by
    simp [ForPower, List.any_eq_true, power_iff]
  have no : rs.any (fun r => power d r k == some false) = true ↔ AgainstPower d k rs := by
    simp [AgainstPower, List.any_eq_true, lack_iff]
  simp only [reports, ← yes, ← no]
  cases e <;> cases rs.any (fun r => power d r k == some true) <;>
    cases rs.any (fun r => power d r k == some false) <;> decide

def denied (x : Offer) (v : View) (rs : List Roll) :=
  attempted x v && reports x.doc v.known rs == .no

def Defect (x : Offer) (v : View) (rs : List Roll) :=
  Attempt x v ∧ AgainstPower x.doc v.known rs ∧ ¬ ForPower x.doc v.known rs

theorem denied_iff (x v rs) : denied x v rs = true ↔ Defect x v rs := by
  rw [denied, Bool.and_eq_true, attempted_iff, beq_iff_eq, reports_iff]
  rfl



def omitted (x : Offer) (v : View) :=
  due x v && both x.doc v.known x.sale.proofs == .no

def failed (x : Offer) (v : View) (rs : List Roll) :=
  omitted x v || denied x v rs

def Failure (x : Offer) (v : View) (rs : List Roll) :=
  (Bound x v ∧ x.doc.m.date.through v.cut = true ∧ both x.doc v.known x.sale.proofs = .no) ∨
    Defect x v rs

theorem failed_iff (x v rs) : failed x v rs = true ↔ Failure x v rs := by
  simp [failed, omitted, due, Failure, bound_iff, denied_iff, and_assoc]



def acquire (b : Book) (x : Offer) (v : View) (rs : List Roll) :=
  if attempted x v && current b x.doc v.known && reports x.doc v.known rs == .yes
  then original b x.sale v.known else none

def Passage (b : Book) (x : Offer) (v : View) (rs : List Roll) (z : Share) (ys : List Bond) :=
  Bound x v ∧ x.doc.m.date.through v.cut = true ∧
  (∃ r ∈ rs, Posted b {x.sale with roll := r} v.known z ys) ∧
  ¬ AgainstPower x.doc v.known rs

theorem acquire_iff (b x v rs z ys) :
    acquire b x v rs = some (z,ys) ↔ Passage b x v rs z ys := by
  unfold acquire
  constructor
  · intro h
    split at h
    · rename_i ok
      simp only [Bool.and_eq_true, attempted_iff, beq_iff_eq, reports_iff] at ok
      obtain ⟨⟨⟨u,d,_⟩,time⟩,⟨r,i,c,a⟩,n⟩ := ok
      refine ⟨u,d,⟨r,i,(post_iff ..).mp ?_⟩,n⟩
      have p := (power_iff ..).mpr (And.intro c a)
      change (if current b x.doc v.known && power x.doc r v.known == some true
        then original b x.sale v.known else none) = _
      simp only [time,p,beq_self_eq_true,Bool.true_and,if_true]
      exact h
    contradiction
  · rintro ⟨u,d,⟨r,i,p⟩,n⟩
    have good := (post_iff ..).mpr p
    obtain ⟨time,c,a,l,m,_,h,_⟩ := p
    have att : Attempt x v := ⟨u,d,l,m,h⟩
    have e : reports x.doc v.known rs = .yes := (reports_iff ..).mpr ⟨⟨r,i,c,a⟩,n⟩
    have cur : current b x.doc v.known = true := (current_iff ..).mpr time
    unfold post at good
    split at good
    · rw [if_pos (by simp [(attempted_iff ..).mpr att,cur,e])]
      exact good
    contradiction

theorem exclusive (b x v rs) (h : failed x v rs = true) :
    acquire b x v rs = none := by
  unfold acquire
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq, attempted] at ok
    rw [failed, Bool.or_eq_true] at h
    rcases h with h|h
    · have g := ((Bool.and_eq_true ..).mp h).2
      simp [ok.1.1.1.2] at g
    · exact ((reports_iff ..).mp ok.2).2 ((denied_iff ..).mp h).2.1 |>.elim
  rfl

end Dogma.Cession.SecondDisposition
