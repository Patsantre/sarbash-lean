import Dogma.AlertPortionNotice
import Dogma.OriginalReceiptDuty



set_option autoImplicit false

namespace Dogma.Personal.Alert.Portion
open Arrangement Arrangement.Source
open Surplus (Facts Available ask ask_iff brief Review attach)
open Transfer Transfer.SuretyOutcome
open Papers.Listing.Bundle (unpaid)



def review (c : Cover) (a : Joint) (f : File) (w : Basis) (v : View) : Option Review :=
  match ask c a.birth a.previous a.complete f w v, OriginalReceipt.transfer c a with
  | some b, some z =>
    if f.stop = a.actual.time ∧ z.successor.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f
    then some (attach f w v b z) else none
  | _, _ => none

theorem review_iff (c a f w v y) :
    review c a f w v = some y ↔
    ask c a.birth a.previous a.complete f w v = some y.initial ∧
    OriginalReceipt.transfer c a = some y.title ∧
    f.stop = a.actual.time ∧ y.title.successor.units ≤ f.p.amount ∧
    a.actual.uid ∉ serials f ∧ y = attach f w v y.initial y.title := by
  cases h : ask c a.birth a.previous a.complete f w v with
  | none => simp [review,h]
  | some b =>
    cases t : OriginalReceipt.transfer c a with
    | none => simp [review,h,t]
    | some z =>
      simp only [review,h,t,Option.some.injEq]
      constructor
      · split
        · next e => rw [Option.some.injEq]; rintro rfl; exact ⟨rfl,rfl,e.1,e.2.1,e.2.2,rfl⟩
        · exact False.elim
      · rintro ⟨rfl,rfl,s,u,k,p⟩
        rw [if_pos ⟨s,u,k⟩,Option.some.injEq]
        exact p.symm


def Linked (c : Cover) (a : Joint) (f : File) (z : Result) :=
  Facts c a.birth a.previous a.complete f ∧ OriginalReceipt.Established c a z ∧
  f.stop = a.actual.time ∧ z.successor.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f

theorem title_iff (c a f w v z) :
    (review c a f w v).map Review.title = some z ↔ Linked c a f z := by
  rw [Option.map_eq_some',Linked,← OriginalReceipt.transfer_iff]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨s,t,l,u,k,_⟩ := (review_iff ..).mp h
    exact ⟨((ask_iff ..).mp s).1,t,l,u,k⟩
  · rintro ⟨r,t,l,u,k⟩
    exact ⟨attach f w v (brief c a.previous f w v) z,
      (review_iff ..).mpr ⟨(ask_iff ..).mpr ⟨r,rfl⟩,t,l,u,k,rfl⟩,rfl⟩



theorem account {c a f w v y} (h : review c a f w v = some y) :
    (OriginalReceipt.record c a).payment.paid = ⟨c.i.id,a.actual,y.title.successor.units⟩ ∧
    a.actual.what.giver = c.i.surety ∧ a.actual.what.recipient = c.original.creditor ∧
    f.stop = a.actual.time ∧ y.title.date = a.actual.time ∧ y.title.terms = c.terms ∧
    y.title.successor = {c.original with creditor := c.i.surety, units := OriginalReceipt.booked c a} ∧
    0 < y.title.successor.units ∧
    OriginalReceipt.Applied (unpaid c a) (OriginalReceipt.cap c (unpaid c a))
      a.actual.what.units y.title.successor.units ∧
    y.title.successor.units ≤ y.initial.inclusive.withinLimit ∧
    y.title.successor.units + (a.actual.what.units - OriginalReceipt.booked c a) =
      a.actual.what.units ∧
    ∃ n, Received c.original a.actual.time a.previous n ∧
      n + y.title.held + y.title.successor.units = c.original.units := by
  obtain ⟨s,t,l,u,_⟩ := (review_iff ..).mp h
  obtain ⟨p,g,r,_⟩ := OriginalReceipt.payment t
  obtain ⟨b,date,terms,pos,_,ap,_,pay,sum⟩ := OriginalReceipt.amounts t
  refine ⟨p,g,r,l,date,terms,b,pos,ap,?_,pay,sum⟩
  obtain ⟨k,e⟩ := (ask_iff ..).mp s
  have early : f.p.called.through a.actual.time = true := by
    rw [← l,Moment.through,k.called,Bool.or_true]
  have vol := cut_monotone c.original a.previous f.p.called a.actual.time early
  have lim := ap.2.1
  have left := ap.1
  rw [e]
  simp only [brief,Surplus.measure,ceiling,cap,Nat.le_min]
  unfold OriginalReceipt.cap at lim
  unfold unpaid at lim left
  cases m : c.i.totalPaymentLimit <;> simp [m] at lim ⊢ <;> omega

theorem sameReceipt {c a f w v y} (h : review c a f w v = some y) (mode inventory es) :
    (OriginalReceipt.read c a mode inventory es).map
      (fun r => (r.title,r.payment,r.excess)) =
      some (y.title,⟨c.i.id,a.actual,y.title.successor.units⟩,
        a.actual.what.units - y.title.successor.units) := by
  rw [OriginalReceipt.read,((review_iff ..).mp h).2.1]
  rfl



def assess (c : Cover) (a : Joint) (f : File) (x : Filing) (w : Basis) (v : View) :
    Option (Review × Cession.Receipt × Nat) :=
  if x = filing c f then
    (review c a f w v).map fun y =>
      (y,(OriginalReceipt.record c a).payment.paid,a.actual.what.units - y.title.successor.units)
  else none

theorem assess_iff (c a f x w v y p n) :
    assess c a f x w v = some (y,p,n) ↔ Presented c f x ∧ Linked c a f y.title ∧
      y.initial = brief c a.previous f w v ∧ y = attach f w v y.initial y.title ∧
      p = ⟨c.i.id,a.actual,y.title.successor.units⟩ ∧ y.title.successor.units + n = a.actual.what.units := by
  rw [assess,← filing_iff]
  split
  · next hx =>
    rw [and_iff_right hx,Option.map_eq_some']
    constructor
    · rintro ⟨u,h,e⟩
      cases e
      obtain ⟨s,t,l,m,k,r⟩ := (review_iff ..).mp h
      obtain ⟨facts,b⟩ := (ask_iff ..).mp s
      obtain ⟨_,_,_,_,_,ap,_,_,_⟩ := OriginalReceipt.amounts t
      have le := ap.2.2.1
      exact ⟨⟨facts,(OriginalReceipt.transfer_iff ..).mp t,l,m,k⟩,b,r,(account h).1,by omega⟩
    · rintro ⟨⟨g,t,l,m,k⟩,b,r,pay,total⟩
      have h := (review_iff c a f w v y).mpr
        ⟨(ask_iff ..).mpr ⟨g,b⟩,(OriginalReceipt.transfer_iff ..).mpr t,l,m,k,r⟩
      refine ⟨y,h,?_⟩
      rw [(account h).1,pay,show a.actual.what.units - y.title.successor.units = n by omega]
  · next hx => simp [hx]


theorem lists {c a f w v y} (h : review c a f w v = some y) (d) :
    (d ∈ y.lost ↔ Available f d ∧ Trigger c f w ∧ Shortfall f v d) ∧
    (d ∈ y.kept ↔ Available f d ∧ ¬ (Trigger c f w ∧ Shortfall f v d)) := by
  obtain ⟨s,_,_,_,_,e⟩ := (review_iff ..).mp h
  obtain ⟨r,b⟩ := (ask_iff ..).mp s
  have gate : excludedBy w v (atPayment f) d = true ↔
      Available f d ∧ Trigger c f w ∧ Shortfall f v d := by
    have gap := shortfall_iff s d
    rw [b] at gap
    rw [Surplus.gap_iff w v (atPayment f) d r.standard,Surplus.required]
    change _ ∧ Surplus.Gap v (brief c a.previous f w v).instruction d ↔ _
    rw [gap,trigger_iff r]
    simp [and_assoc,and_left_comm,and_comm]
  rw [congrArg Review.lost e,congrArg Review.kept e]
  change (d ∈ f.issues.filter (excludedBy w v (atPayment f)) ↔ _) ∧
    (d ∈ f.issues.filter (fun j => j.available.earlier f.stop &&
      !(excludedBy w v (atPayment f) j)) ↔ _)
  simp only [List.mem_filter,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,gate]
  constructor
  · exact ⟨And.right,fun z => ⟨z.1.1,z⟩⟩
  · rw [← and_assoc]
    exact and_congr_right fun m => by simp [show Available f d from m]



def Scope (c : Cover) (a : Joint) (f : File) (q : Bond) (d : Defect) :=
  Facts c a.birth a.previous a.complete f ∧ OriginalReceipt.Grounded c a q.units ∧
  f.stop = a.actual.time ∧ q.units ≤ f.p.amount ∧ a.actual.uid ∉ serials f ∧
  q = {c.original with creditor := c.i.surety, units := q.units} ∧ Available f d

theorem scope_iff (c a f w v q d) :
    (∃ y, review c a f w v = some y ∧ q = y.title.successor ∧ Available f d) ↔
    Scope c a f q d := by
  rw [Scope,← OriginalReceipt.grounded_iff]
  constructor
  · rintro ⟨y,h,rfl,m⟩
    obtain ⟨s,t,l,u,k,_⟩ := (review_iff ..).mp h
    obtain ⟨b,_,_,_,n,_⟩ := OriginalReceipt.amounts t
    exact ⟨((ask_iff ..).mp s).1,⟨_,t,rfl⟩,l,u,k,by rw [n,b],m⟩
  · rintro ⟨r,⟨z,t,n⟩,l,u,k,b,m⟩
    have link : Linked c a f z :=
      ⟨r,(OriginalReceipt.transfer_iff ..).mp t,l,n.symm ▸ u,k⟩
    obtain ⟨y,h,rfl⟩ := Option.map_eq_some'.mp ((title_iff c a f w v z).mpr link)
    obtain ⟨right,_,_,_,amt,_⟩ := OriginalReceipt.amounts t
    exact ⟨_,h,b.trans (by rw [← n,amt,right]),m⟩


def canRaise (c : Cover) (a : Joint) (f : File) (w : Basis) (v : View)
    (q : Bond) (d : Defect) : Option Bool :=
  (review c a f w v).bind fun y =>
    if q = y.title.successor ∧ d ∈ f.issues ∧ d.available.earlier f.stop = true
    then some (decide (d ∈ y.kept)) else none

theorem canRaise_iff (c a f w v q d k) :
    canRaise c a f w v q d = some k ↔ Scope c a f q d ∧
      (k = true ↔ ¬ (Trigger c f w ∧ Shortfall f v d)) := by
  rw [← scope_iff c a f w v q d]
  cases h : review c a f w v with
  | none => simp [canRaise,h]
  | some y =>
    simp only [canRaise,h,Option.bind,Option.some.injEq,exists_eq_left']
    split
    · next p =>
      have m : Available f d := p.2
      rw [and_iff_right ⟨p.1,m⟩]
      have kept := (lists h d).2.trans (and_iff_right m)
      rw [← kept]
      cases k <;> simp
    · next p => exact ⟨fun h => by contradiction,fun h => (p h.1).elim⟩

theorem loss_iff (c a f w v q d) :
    canRaise c a f w v q d = some false ↔
      Scope c a f q d ∧ Trigger c f w ∧ Shortfall f v d := by
  simp [canRaise_iff]

theorem preservation_iff (c a f w v q d) (s : Omission.Absent f) :
    canRaise c a f w v q d = some true ↔ Scope c a f q d := by
  rw [canRaise_iff]
  refine ⟨And.left,fun r => ⟨r,iff_of_true rfl ?_⟩⟩
  have n := Omission.silent _ s w
  rw [← trigger_iff r.1,← Surplus.service,n]
  simp

theorem outside_iff (c a f w v q d) :
    canRaise c a f w v q d = none ↔ ¬ Scope c a f q d := by
  rw [← scope_iff c a f w v q d]
  cases h : review c a f w v with
  | none => simp [canRaise,h]
  | some y => simp [canRaise,h,Available]



abbrev Later (c : Cover) (a : Joint) (f : File) (r : Item Bond) :=
  r.deal = c.original.deal ∧ a.actual.time.earlier r.time = true ∧
  r.time.through a.cut = true ∧
  r.uid ∉ a.actual.uid :: (serials f ++ a.previous.map Item.uid)

def contest (c : Cover) (a : Joint) (f : File) (x : Filing) (w : Basis) (v : View)
    (r : Item Bond) (d : Defect) : Option Bool :=
  if x = filing c f ∧ Later c a f r
  then canRaise c a f w v r.what d else none

theorem contest_iff (c a f x w v r d k) :
    contest c a f x w v r d = some k ↔
    Presented c f x ∧ Later c a f r ∧ Scope c a f r.what d ∧
      (k = true ↔ ¬ (Trigger c f w ∧ Shortfall f v d)) := by
  rw [contest,← filing_iff,← canRaise_iff]
  split
  · next h => exact (and_iff_right h.2).symm.trans (and_iff_right h.1).symm
  · next h => exact ⟨fun e => by contradiction,fun e => (h ⟨e.1,e.2.1⟩).elim⟩

theorem priorDuty {c a f x w v r d} (h : contest c a f x w v r d = some false) :
    ∃ b, inquire c a.birth a.previous a.complete f x w v = some b ∧
      d ∈ b.instruction.mustTell ∧ Surplus.Gap v b.instruction d := by
  obtain ⟨p,_,s,k⟩ := (contest_iff ..).mp h
  have both : Trigger c f w ∧ Shortfall f v d := by simpa using k
  have av := s.2.2.2.2.2.2
  obtain ⟨b,q,m⟩ := (duty_iff c a.birth a.previous a.complete f x w v d).mpr
    ⟨p,s.1,both.1,av⟩
  have h0 := q
  rw [inquire,if_pos ((filing_iff ..).mpr p)] at h0
  exact ⟨b,q,m,(shortfall_iff h0 d).mpr ⟨(trigger_iff s.1 w).mpr both.1,both.2⟩⟩



theorem priorDuty_iff (c a f x w v r d) :
    contest c a f x w v r d = some false ↔ Later c a f r ∧ Scope c a f r.what d ∧
      ∃ b, inquire c a.birth a.previous a.complete f x w v = some b ∧
        d ∈ b.instruction.mustTell ∧ Surplus.Gap v b.instruction d := by
  constructor
  · intro h
    obtain ⟨_,l,s,_⟩ := (contest_iff ..).mp h
    exact ⟨l,s,priorDuty h⟩
  · rintro ⟨l,s,b,h,_,gap⟩
    obtain ⟨p,g,e⟩ := (inquire_iff ..).mp h
    have u := (ask_iff c a.birth a.previous a.complete f w v b).mpr ⟨g,e⟩
    obtain ⟨t,k⟩ := (shortfall_iff u d).mp gap
    exact (contest_iff ..).mpr ⟨p,l,s,by simp [(trigger_iff g w).mp t,k]⟩


theorem differentNotice (c a f v q d) :
    (canRaise c a f .claim v q d = some false ∧
     canRaise c a f .lawsuit v q d = some true) ↔
    Scope c a f q d ∧ Letter c f ∧ ¬ InCourt c f ∧ Shortfall f v d := by
  rw [loss_iff,canRaise_iff]
  have different : Basis.lawsuit ≠ .claim := by decide
  simp only [Trigger,true_and,true_iff,different,false_and,false_or]
  constructor
  · rintro ⟨⟨s,l,g⟩,_,n⟩
    have no : ¬ InCourt c f := fun i => n ⟨i,g⟩
    exact ⟨s,l.resolve_right no,no,g⟩
  · rintro ⟨s,l,n,g⟩
    exact ⟨⟨s,.inl l,g⟩,s,fun k => n k.1⟩



theorem collective (f d) :
    Shortfall f (.byDefect .all) d ↔
      ∃ e, Surplus.Available f e ∧ Shortfall f (.byDefect .each) e := by
  constructor
  · rintro (⟨g,h⟩ | ⟨e,h⟩)
    · obtain ⟨e,m,id,_⟩ := h.1.2
      exact ⟨e,m,.inr ⟨g,h,id⟩⟩
    · exact ⟨e,h.1,.inl h⟩
  · rintro ⟨e,_,h | ⟨g,h,_⟩⟩
    · exact .inr ⟨e,h⟩
    · exact .inl ⟨g,h⟩

theorem generalLoss (c a f w q d) :
    canRaise c a f w (.byDefect .all) q d = some false ↔
      Scope c a f q d ∧ ∃ e, canRaise c a f w (.byDefect .each) q e = some false := by
  simp only [loss_iff,collective]
  constructor
  · rintro ⟨s,t,e,m,g⟩
    refine ⟨s,e,?_,t,g⟩
    obtain ⟨i,j,k,l,n,p,_⟩ := s
    exact ⟨i,j,k,l,n,p,m⟩
  · rintro ⟨s,e,r,t,g⟩
    exact ⟨s,t,e,r.2.2.2.2.2.2,g⟩

end Dogma.Personal.Alert.Portion
