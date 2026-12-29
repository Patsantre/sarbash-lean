import Dogma.PactQuorumAdmission

set_option autoImplicit false
namespace Dogma.Cession.Votes.PactQuorum
open Plural.Active (FileAt Tape debtor)




def afterFile (d : Dossier) := Outsider.file d.x.right (Outsider.replace d.x.move d.xs)

def transfer (d : Dossier) (a : Option Clause) (t : Moment) :=
  PartnerPact.project d.x.right d.x.move (bargain d.x d.marks) d.xs
    ((evaluate d (.joint a) t).getD false)

def Moved (d : Dossier) (a : Option Clause) (t : Moment) :=
  PartnerPact.Full d.x.right d.x.move (bargain d.x d.marks) ∧ Admitted d (.joint a) t

theorem transfer_iff (d a t f) :
    transfer d a t = some f ↔ Moved d a t ∧ f = afterFile d := by
  rw [transfer,PartnerPact.project_iff,PartnerPact.getD_iff,pass_iff]
  simp only [Moved,afterFile,and_assoc]

theorem transfer_fixed (x xs s a p)
    (same : selected x a = encode (binding x.move p)) :
    transfer {x := x, xs := xs, marks := s} a x.move.date =
      Outsider.substituteParty x.right x.move (bargain x s) (approvals x s) xs p := by
  rw [transfer,allowed_eq {x := x, xs := xs, marks := s} _ _ _ same]
  rfl

theorem transfer_one (x xs s a) (p : PartnerPact.Alternative)
    (same : selected x a = if controls x.move p.fixed then some (either p.people) else none) :
    transfer {x := x, xs := xs, marks := s} a x.move.date =
      PartnerPact.transfer x.right x.move (bargain x s) (approvals x s) xs p := by
  rw [transfer,oneOf_eq {x := x, xs := xs, marks := s} _ _ _ same]
  rfl

def Holder (d : Dossier) (p : Person) :=
  p = d.x.move.next ∨ p ∈ d.xs ∧ p ≠ d.x.move.old

theorem holders (d p) :
    p ∈ (afterFile d).debt.file.group.holders.ids ↔ Holder d p := Outsider.participants ..

theorem identities {d a t f} (h : transfer d a t = some f) :
    f.debt.file.key = d.x.move.key ∧ f.debt.file.deal = d.x.move.deal ∧
    debtor f = d.x.move.debtor ∧ f.due = d.x.right.terms.due ∧
    f.debt.file.face = d.x.amount ∧
    (∀ p, p ∈ f.debt.file.group.holders.ids ↔ Holder d p) ∧
    d.x.move.old ∉ f.debt.file.group.holders.ids := by
  obtain ⟨⟨full,_,rest,_⟩,rfl⟩ := (transfer_iff ..).mp h
  obtain ⟨deal,key,payer,_,diff,_⟩ := rest.2.1
  refine ⟨key,deal,payer,rfl,full.2.1,holders d,?_⟩
  rw [holders]
  simp [Holder,diff]



theorem ceiling_iff {d a t} (h : Moved d a t) (p : Person) :
    Plural.Active.ceiling (afterFile d).debt (debtor (afterFile d)) p =
      some d.x.right.b.units ↔ Holder d p := by
  rw [← holders]
  constructor
  · exact fun e => ((Plural.Active.ceiling_iff ..).mp e).2.2.1
  intro i
  obtain ⟨_,⟨⟨dist,_,out,many,nopay⟩,_⟩,rest,_⟩ := h
  have frame : Plural.Frame (afterFile d).debt.file := by
    refine ⟨.cons (fun e => nomatch e) .nil,.cons (fun m => out (List.mem_filter.mp m).1)
      (filtered dist (· != d.x.move.old)),?_,rest.2.2.1⟩
    intro k j
    change k ∈ [d.x.right.b.debtor] at j
    simp at j
    have eq := j.trans rest.2.1.2.2.1
    rw [holders,eq]
    exact fun m => m.elim rest.2.1.2.2.2.2.2.1 (fun y => nopay y.1)
  have rem : ∃ q ∈ d.xs, q ≠ d.x.move.old := by
    apply Classical.byContradiction
    intro no
    have bound := distinct_le (xs := [d.x.move.old]) dist fun q j => by
      by_cases e : q = d.x.move.old
      · simp [e]
      exact False.elim (no ⟨q,j,e⟩)
    exact (by decide : ¬ 2 ≤ 1) (Nat.le_trans many bound)
  obtain ⟨q,j,k⟩ := rem
  have plural : Plural.Active.active (afterFile d).debt = true := by
    apply (Plural.JointDuty.determined_iff ..).mpr
    exact ⟨frame,⟨d.x.move.next,(holders ..).mpr (.inl rfl),q,
      (holders ..).mpr (.inr ⟨j,k⟩),fun e => out (e.symm ▸ j)⟩,.inr (.inl rfl)⟩
  apply (Plural.Active.asInteger ..).mpr
  have payer : debtor (afterFile d) ∈ (afterFile d).debt.file.group.payers.ids :=
    List.mem_cons.mpr (.inl rfl)
  refine ⟨⟨d.x.right.b.units,1⟩,(Plural.Active.assigned ..).mpr ⟨plural,payer,i,frame,payer,?_⟩,
    Nat.mul_one _⟩
  exact .inr ⟨by simp [Plural.JointDuty.determined,afterFile,Outsider.file,
    Plural.File.side,Parties.Side.plural],.inl ⟨rfl,rfl⟩⟩


open Plural.Active



def view (d : Dossier) (a : Option Clause) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) (p : Person) := do
  let f ← transfer d a t
  guard (Outsider.clearTape d.x.move q t)
  Balance.check u v f q t p

def History (d : Dossier) (a : Option Clause) (u : Plural.Active.Effect) (v : Priority)
    (q : Tape) (t : Moment) (z : Plural.Passive.Book) :=
  let f := afterFile d
  let events := scope f q t
  Moved d a t ∧ Outsider.clearTape d.x.move q t = true ∧ Coherent f events ∧
    Moves u v f events.demands (start f) events.handovers z

theorem view_check (d a u v q t p y) :
    view d a u v q t p = some y ↔ Moved d a t ∧ Outsider.clearTape d.x.move q t = true ∧
      Balance.check u v (afterFile d) q t p = some y := by
  unfold view
  simp only [bind,Option.bind_eq_some,transfer_iff]
  cases h : Outsider.clearTape d.x.move q t <;> simp [guard,h,and_assoc]

theorem view_iff (d a u v q t p y) :
    view d a u v q t p = some y ↔ Holder d p ∧ ∃ z, History d a u v q t z ∧
      Balance.response (afterFile d) v q t p z.due = y := by
  rw [view_check,Balance.result,holders]
  constructor
  · rintro ⟨m,c,i,z,r,w,e⟩
    exact ⟨i,z,⟨m,c,r,w⟩,e⟩
  · rintro ⟨i,z,⟨m,c,r,w⟩,e⟩
    exact ⟨m,c,i,z,r,w,e⟩

theorem conserved {d a u v q t z} (h : History d a u v q t z) :
    z.due + Plural.sum z.credits = d.x.right.b.units := by
  exact (Plural.Active.conserved h.2.2.2).1

theorem closed_iff (d a u v q t p) :
    view d a u v q t p = some .closed ↔ Holder d p ∧
      ∃ z, History d a u v q t z ∧ Plural.sum z.credits = d.x.right.b.units := by
  rw [view_check,Balance.closed_iff,holders]
  simp only [Plural.Active.evaluate_iff]
  constructor
  · rintro ⟨m,c,i,z,⟨r,w⟩,e⟩
    have h : History d a u v q t z := ⟨m,c,r,w⟩
    exact ⟨i,z,h,by simpa [e] using conserved h⟩
  · rintro ⟨i,z,h,e⟩
    have k := conserved h
    exact ⟨h.1,h.2.1,i,z,h.2.2,by omega⟩

theorem all_closed {d a u v q t p} (h : view d a u v q t p = some .closed) (k) :
    view d a u v q t k = some .closed ↔ Holder d k := by
  rw [closed_iff,and_iff_left ((closed_iff ..).mp h).2]





structure Presented (d : Dossier) (l : Letter) (w : Wire) (t : Moment) : Prop where
  who : Holder d l.what.creditor
  right : l.what.key = d.x.move.key
  deal : l.deal = d.x.move.deal
  toDebtor : l.what.debtor = d.x.move.debtor
  payment : Qualifies ((afterFile d).debt.file.route (debtor (afterFile d)) l.what.creditor) w
  fresh : l.uid ≠ d.x.move.id ∧ w.uid ≠ d.x.move.id ∧ l.uid ≠ w.uid
  later : d.x.move.date.earlier l.time = true
  due : d.x.right.terms.due.through l.time = true
  order : l.time.earlier w.time = true
  seen : w.time.through t = true

private theorem one_target {f : FileAt} {cut l}
    (liveAt : live f (debtor f) cut l = true) (v : Priority) :
    target v f (debtor f) cut [l] = .only l.what.creditor := by
  have same : blocks f (debtor f) cut l l = false := by simp [blocks,Moment.earlier]
  simp [target,free,candidates,Plural.Active.selected,liveAt,same,resolve]
  <;> rfl

theorem receipt {d a t l w} (m : Moved d a t) (h : Presented d l w t)
    (u : Plural.Active.Effect) (v : Priority) :
    let f := afterFile d
    let q : Tape := ⟨[l],[w]⟩
    let n := d.x.right.b.units
    Outsider.clearTape d.x.move q t = true ∧
    Plural.Active.evaluate u v f q t =
      some ⟨n - w.what.units,[(l.what.creditor,min n w.what.units)],w.what.units - n⟩ ∧
    Balance.destination f v q t = .only l.what.creditor ∧
    ∀ p, Balance.filed f q t p = (l.what.creditor == p) := by
  let f := afterFile d
  let q : Tape := ⟨[l],[w]⟩
  have matchRight := m.2.2.1.2.1
  have pos := m.2.2.1.2.2.1
  have cap := (ceiling_iff m _).mpr h.who
  have called (cut : Moment) (e : l.time.earlier cut = true) :
      live f (debtor f) cut l = true := by
    exact (Plural.Active.live_iff ..).mpr ⟨h.right.trans matchRight.2.1.symm,h.deal.trans matchRight.1.symm,
      matchRight.2.2.1.trans h.toDebtor.symm,availableShare _ _ _ _ cap pos,h.due,e,rfl⟩
  have time := h.order
  have byCut : l.time.earlier (after t) = true :=
    Moment.trans time (by rw [by_now]; exact h.seen)
  have inc := called _ byCut
  have within : scope f q t = q := by
    have k : w.what.forKey = f.debt.file.key := h.payment.2.1
    have b : w.deal = f.debt.file.deal := h.payment.1
    simp [scope,q,Trace.snapshot,inc,k,b,h.seen]
  have before : l.time ≠ w.time := by
    intro e
    simp [e,Moment.earlier] at time
  have dest := one_target (called _ h.order) v
  have rec : w.what.recipient = l.what.creditor := h.payment.2.2.1.2.1.symm
  have perm : Plural.Active.permission u v f [l] w = some true := by
    apply (Plural.Active.permission_iff ..).mpr
    exact ⟨by simpa using before,(effect_iff ..).mpr (.inr (.inr (by rw [rec]; exact dest)))⟩
  have consistent : Coherent f q := by
    refine ⟨((Plural.Active.ceiling_iff ..).mp cap).1,rfl,
      (ceiling_iff m _).mpr (.inl rfl),?_,.cons _ _ .nil (by simp),?_⟩
    · exact .cons (by simp [h.fresh.2.2]) (.cons (by simp) .nil)
    · intro y i
      change y ∈ [w] at i
      simp at i
      subst y
      rw [rec]
      exact ⟨⟨List.mem_cons.mpr (.inl rfl),(holders ..).mpr h.who⟩,h.payment,.inl rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · have moved := m.2.2.1.1
    simp [Outsider.clearTape,h.later,Moment.trans h.later h.order,h.fresh.1,h.fresh.2.1,moved]
  · apply (Plural.Active.evaluate_iff ..).mpr
    rw [show scope (afterFile d) ⟨[l],[w]⟩ t = _ from within]
    refine ⟨consistent,.step (.inl ⟨pos,perm,rfl⟩) ?_⟩
    simp only [Plural.Passive.credit,Plural.Active.start,rec,Nat.zero_add]
    exact .done _
  · change Balance.destination f v q t = _
    rw [Balance.destination,within]
    exact one_target inc v
  · intro p
    change Balance.filed f q t p = _
    rw [Balance.filed,within]
    simp [q]


theorem payment_iff (d a u v t l w p y) (h : Presented d l w t) :
    view d a u v ⟨[l],[w]⟩ t p = some y ↔
      Moved d a t ∧ Holder d p ∧
      y = (if d.x.right.b.units ≤ w.what.units then .closed else
        .ready (d.x.right.b.units - w.what.units) (l.what.creditor == p)
          (.only l.what.creditor)) := by
  rw [view_check]
  by_cases m : Moved d a t
  · obtain ⟨clear,book,dest,filed⟩ := receipt m h u v
    have due : (afterFile d).due.through t = true := by
      have i := h.due
      have j := h.order
      have k := h.seen
      change d.x.right.terms.due.through t = true
      simp only [Moment.through_iff,Moment.before_iff] at *
      omega
    have l0 : late (afterFile d) (debtor (afterFile d)) p t = false := rfl
    simp only [m,clear,true_and,Balance.check,Parties.member_iff,holders,book,
      Option.map_some,Balance.response,due,l0,filed,dest,Nat.sub_eq_zero_iff_le]
    split
    · next i =>
      have yesP := (holders ..).mp ((Parties.member_iff ..).mp i)
      simp [yesP,Nat.sub_eq_zero_iff_le]
      exact eq_comm
    · next i =>
      have noP := mt ((Parties.member_iff ..).mpr ∘ (holders ..).mpr) i
      simp [noP]
  · simp [m]

theorem release_iff (d a u v t l w p) (h : Presented d l w t) :
    view d a u v ⟨[l],[w]⟩ t p = some .closed ↔
      Moved d a t ∧ Holder d p ∧ d.x.right.b.units ≤ w.what.units := by
  rw [payment_iff _ _ _ _ _ _ _ _ _ h]
  split <;> simp_all

theorem remainder_iff (d a u v t l w p n b k) (h : Presented d l w t) :
    view d a u v ⟨[l],[w]⟩ t p = some (.ready n b k) ↔
      Moved d a t ∧ Holder d p ∧ w.what.units < d.x.right.b.units ∧
      n = d.x.right.b.units - w.what.units ∧ b = (l.what.creditor == p) ∧
      k = .only l.what.creditor := by
  rw [payment_iff _ _ _ _ _ _ _ _ _ h]
  split
  · next e => simp [Nat.not_lt.mpr e]
  · next e => simp [Nat.lt_of_not_le e,and_assoc]

end Dogma.Cession.Votes.PactQuorum
