import Dogma.SecondDisposition
import Dogma.AuthorityPoolStable

set_option autoImplicit false

namespace Dogma.Cession.SecondDisposition
open AuthorityThen Warranty.Classification



structure Case where
  initial : Book
  a : Offer
  c : Offer
  view : View
  extra : List Roll := []

def Case.inquiry (q : Case) : Inquiry := ⟨q.initial,q.c.sale,some q.a.sale⟩
def Case.rolls (q : Case) := Pool.copies q.inquiry q.extra

def linked (q : Case) :=
  q.a.doc.right == q.c.doc.right && q.a.file.contract != q.c.file.contract &&
    Warranty.matched q.c.doc.m (.prior q.a.doc.m)

def Linked (q : Case) : Prop :=
  q.a.doc.right = q.c.doc.right ∧ q.a.file.contract ≠ q.c.file.contract ∧
  Priority.aligned q.a.doc.m q.c.doc.m = true ∧ q.a.doc.m.next ≠ q.c.doc.m.next ∧
  q.a.doc.m.date.earlier q.c.doc.m.date = true

theorem linked_iff (q) : linked q = true ↔ Linked q := by
  have rival : Warranty.rivals q.a.doc.m q.c.doc.m = true ↔
      Priority.aligned q.a.doc.m q.c.doc.m = true ∧ q.a.doc.m.next ≠ q.c.doc.m.next :=
    Priority.rival ..
  simp [Linked, linked, Warranty.matched, rival, and_assoc]




def first (q : Case) :=
  if q.a.doc.m.date.earlier q.c.doc.m.date then acquire q.initial q.a q.view q.rolls else none

def Earlier (q : Case) (z : Share) (ys : List Bond) :=
  q.a.doc.m.date.earlier q.c.doc.m.date = true ∧ Passage q.initial q.a q.view q.rolls z ys

theorem earlier_iff (q z ys) : first q = some (z,ys) ↔ Earlier q z ys := by
  cases h : q.a.doc.m.date.earlier q.c.doc.m.date <;> simp [first,Earlier,h,acquire_iff]

def First (q : Case) := ∃ z ys, Earlier q z ys

theorem first_iff (q) : (first q).isSome = true ↔ First q := by
  simp only [First, ← earlier_iff]
  cases first q with
  | none => simp
  | some p => cases p; simp

theorem unresolvedOrder (q : Case) (h : q.a.doc.m.date.earlier q.c.doc.m.date = false) :
    first q = none ∧ linked q = false := by
  simp [first,linked,Warranty.matched,h]

theorem stoppedFirst (q : Case) (h : failed q.a q.view q.rolls = true) : first q = none := by
  simp [first,exclusive _ _ _ _ h]



def retained (q : Case) :=
  linked q && current q.initial q.a.doc q.view.known && failed q.a q.view q.rolls

def second (q : Case) :=
  if retained q then
    acquire (nextBook q.c.sale q.view.known q.initial.bonds) q.c q.view q.rolls
  else none

def Second (q : Case) (z : Share) (ys : List Bond) :=
  Linked q ∧ Current q.initial q.a.doc q.view.known ∧ Failure q.a q.view q.rolls ∧
    Passage (nextBook q.c.sale q.view.known q.initial.bonds) q.c q.view q.rolls z ys

theorem second_iff (q z ys) : second q = some (z,ys) ↔ Second q z ys := by
  have keep : retained q = true ↔
      Linked q ∧ Current q.initial q.a.doc q.view.known ∧ Failure q.a q.view q.rolls := by
    simp [retained,linked_iff,current_iff,failed_iff,and_assoc]
  unfold second
  split
  · rename_i k
    obtain ⟨a,b,c⟩ := keep.mp k
    simp only [Second, a,b,c,true_and,acquire_iff]
  · rename_i k
    exact ⟨(fun h => by cases h),fun h => (k (keep.mpr ⟨h.1,h.2.1,h.2.2.1⟩)).elim⟩

theorem noDouble (q z ys) (ok : second q = some (z,ys)) :
    first q = none := by
  have h := (second_iff ..).mp ok
  exact stoppedFirst q ((failed_iff ..).mpr h.2.2.1)



theorem spentTitle (q : Case) (h : First q) (id : Linked q) :
    ∃ r ∈ q.rolls, ∃ z ys, post q.initial {q.a.sale with roll := r} q.view.known = some (z,ys) ∧
      z.atDate.earlier q.c.doc.m.date = true ∧ z.prior.b.units = 0 ∧
      replace q.c.doc.right.b .creditor q.a.doc.m.next ∈ ys ∧
      q.c.doc.right.b ∉ ys ∧
      ∀ u, post (nextBook q.c.sale q.view.known ys) {q.c.sale with roll := u} q.view.known = none := by
  obtain ⟨z,ys,_,_,_,⟨r,i,p⟩,_⟩ := h
  have step := (post_iff ..).mpr p
  obtain ⟨_,_,_,date,_,zero,_⟩ := combined _ _ _ _ _ step
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,port⟩ := p
  have replaceRight : portfolio q.initial.bonds q.c.doc.right.b .creditor q.a.doc.m.next =
      some ys := by rw [← id.1]; exact port
  have early : z.atDate = q.a.doc.m.date := date
  exact ⟨r,i,z,ys,step,early.symm ▸ id.2.2.2.2,zero,(acquired _ _ _ _ _ replaceRight).2.1,
    spent _ _ _ _ replaceRight,fun u =>
      cannotRepeat _ _ {q.c.sale with roll := u} _ _ _ step id.1⟩

def repeated (q : Case) := linked q && (first q).isSome && attempted q.c q.view

def Repetition (q : Case) := Linked q ∧ First q ∧ Attempt q.c q.view

theorem repeated_iff (q) : repeated q = true ↔ Repetition q := by
  simp [repeated,Repetition,linked_iff,first_iff,attempted_iff,and_assoc]

def personal (x : Offer) (v : View) (rs : List Roll) : List Request :=
  if denied x v rs then [route x.doc.m .narrow .context .authority] else []

def earlierRequests (q : Case) := personal q.a q.view q.rolls

def requests (q : Case) :=
  (if repeated q then [route q.c.doc.m .narrow .context (.prior q.a.doc.m)] else []) ++
    personal q.c q.view q.rolls

def direct (x : Offer) : Request :=
  ⟨x.doc.m,x.doc.m.next,x.doc.m.old,.authority,.separateCondition⟩

def previous (q : Case) : Request :=
  ⟨q.c.doc.m,q.c.doc.m.next,q.c.doc.m.old,.prior q.a.doc.m,.separateCondition⟩

theorem personal_iff (x v rs w) :
    w ∈ personal x v rs ↔ Defect x v rs ∧ w = direct x := by
  cases h : denied x v rs <;> simp [personal,← denied_iff,h] <;> rfl

theorem requests_iff (q w) :
    w ∈ requests q ↔ (Repetition q ∧ w = previous q) ∨
      (Defect q.c q.view q.rolls ∧ w = direct q.c) := by
  rw [requests,Joint.append,personal_iff]
  apply or_congr_left
  cases h : repeated q <;> simp [← repeated_iff,h] <;> rfl



theorem authority_iff (q) :
    direct q.c ∈ requests q ↔ Attempt q.c q.view ∧
      (∃ r ∈ q.rolls, Covers q.c.doc r q.view.known ∧ ¬ Active q.c.doc r) ∧
      ∀ r ∈ q.rolls, Covers q.c.doc r q.view.known → ¬ Active q.c.doc r := by
  simp [requests_iff,direct,previous,Defect,AgainstPower,ForPower]


theorem prior_iff (q) :
    previous q ∈ requests q ↔ Linked q ∧ First q ∧ Attempt q.c q.view := by
  simp [requests_iff,direct,previous,Repetition]




theorem poolSingle (x : Offer) (v : View) (rs : List Roll) (b : Book)
    (a : Attempt x v) (time : Current b x.doc v.known)
    (ok : (original b x.sale v.known).isSome = true) :
    direct x ∈ personal x v rs ↔ Pool.Proven ⟨b,x.sale,none⟩ rs v.known .authority := by
  have usable (r : Roll) : (original b {x.sale with roll := r} v.known).isSome = true := ok
  have stamp := (current_iff ..).mpr time
  simp [personal_iff,Defect,a,AgainstPower,ForPower,Pool.Proven,Pool.Consistent,
    Pool.one,← supports_iff,AuthorityThen.supports,basis,Option.all,usable,Offer.doc,
    lack_iff,Ne,power_iff] at stamp ⊢
  simp [stamp]



theorem contrary (q : Case) (r : Roll) (i : r ∈ q.rolls)
    (h : power q.a.doc r q.view.known = some false) :
    first q = none ∧ previous q ∉ requests q ∧
    (direct q.c ∈ requests q ↔ Defect q.c q.view q.rolls) ∧
    ∀ w, w ∉ Pool.evaluate q.inquiry q.view.known q.view.cut q.view.known {} q.extra := by
  have neg : AgainstPower q.a.doc q.view.known q.rolls := ⟨r,i,(lack_iff ..).mp h⟩
  have no : ¬ First q := by
    rintro ⟨_,_,_,_,_,_,n⟩
    exact n neg
  refine ⟨?_,fun m => no ((prior_iff ..).mp m).2.1,?_,?_⟩
  · rw [← first_iff] at no
    cases e : first q <;> simp_all
  · simp [requests_iff,direct,previous]
  · intro w m
    obtain ⟨_,_,_,_,c,p,_⟩ := (Pool.exact ..).mp m
    exact Pool.contraryFirst q.initial q.c.sale q.a.sale _ _ c r i h p


theorem invisible (d : Holder.Document.Draft) (r : Roll) (k : Moment) (rs : List Roll)
    (late : k.earlier r.known = true) :
    reports d k (r :: rs) = reports d k rs := by
  have missing : power d r k = none := by
    apply (unknown_iff ..).mpr
    rintro ⟨_,_,_,_,_,_,h,_⟩
    rw [Moment.through_iff] at h
    rw [Moment.before_iff] at late
    omega
  simp [reports,missing]
  rfl




theorem afterDenial (q : Case) (h : direct q.a ∈ earlierRequests q)
    (id : Linked q) (time : Current q.initial q.a.doc q.view.known) (act : Attempt q.c q.view) :
    first q = none ∧ requests q = personal q.c q.view q.rolls ∧
    second q = (if reports q.c.doc q.view.known q.rolls = .yes
      then original (nextBook q.c.sale q.view.known q.initial.bonds) q.c.sale q.view.known
      else none) := by
  have defect := ((personal_iff ..).mp h).1
  have stopped : failed q.a q.view q.rolls = true := (failed_iff ..).mpr (.inr defect)
  have ff : first q = none := stoppedFirst q stopped
  have ready : retained q = true := by
    simp [retained,linked_iff,id,current_iff,time,stopped]
  have date : q.c.doc.m.date.through q.view.known = true := by
    have l := (Moment.through_iff ..).mp act.2.1
    have r := (Moment.through_iff ..).mp act.1.1
    rw [Moment.through_iff]
    omega
  have newBook : current (nextBook q.c.sale q.view.known q.initial.bonds)
      q.c.doc q.view.known = true :=
    (current_iff ..).mpr ⟨rfl,date,by simp [nextBook,Moment.through_iff]⟩
  exact ⟨ff,by simp [requests,repeated,ff],by
    simp [second,ready,acquire,(attempted_iff ..).mpr act,newBook]⟩


def Stock (b : Book) (x : Offer) :=
  b.bonds.filter (address x.doc.right.b) = [x.doc.right.b] ∧
  b.bonds.filter (address (replace x.doc.right.b .creditor x.doc.m.next)) = []



theorem mechanics (b x v) (a : Attempt x v) (stock : Stock b x) :
    ∃ ys, original b x.sale v.known =
      some (splitAt x.doc.right x.doc.m x.doc.right.b.units,ys) := by
  obtain ⟨⟨known,formed,right,move,_,_,title,desc,⟨p,term,price,_⟩⟩,cut,l,r,permit⟩ := a
  obtain ⟨_,matchesR,pos,ordinary,_⟩ := formed
  have id : Matches x.doc.right x.doc.m := by
    rw [← right,← move]
    exact matchesR
  rw [right] at pos ordinary
  have time : x.doc.m.date.through v.known = true := by
    simp only [Moment.through_iff] at known cut ⊢
    omega
  have subject : Votes.lawfulSubject x.doc.right x.doc.m x.doc.right.b.units x.sale.votes = true :=
    (Votes.object_iff ..).mpr ⟨permit.1,by
      obtain ⟨ps,e,_⟩ := permit.2.2.1
      exact ⟨ps,e⟩,permit.2.2.2⟩
  have priceBasis : x.doc.exchange.price.basis = .agreement := by
    rw [← price]
    rcases (Exchange.price_iff ..).mp term with ⟨_,_,_,_,rfl⟩ | ⟨_,_,_,_,rfl⟩ <;> rfl
  have slot : ∃ ys, portfolio b.bonds x.doc.right.b .creditor x.doc.m.next = some ys := by
    obtain ⟨_,_,deb,old,diff,other,neq⟩ := id
    exact ⟨_,(portfolio_iff ..).mpr ⟨by rw [deb,old]; exact Ne.symm neq,
      by rw [deb]; exact Ne.symm other,by rw [old]; exact Ne.symm diff,
      pos,stock.1,stock.2,rfl⟩⟩
  obtain ⟨ys,result⟩ := slot
  refine ⟨ys,(Holder.Document.proved ..).mpr
    ⟨(signed_iff ..).mpr l,(signed_iff ..).mpr r,(Votes.title_iff ..).mpr
      ⟨subject,.inl permit,?_⟩,title,priceBasis,desc,result⟩⟩
  · refine ⟨⟨_,rfl,by simp [Moment.through_iff],time⟩,time,id,pos,ordinary,
      ⟨rfl,rfl,rfl,rfl⟩,?_,rfl,?_⟩
    · simpa [count,Holder.Document.choice] using pos
    · simp [count,Holder.Document.choice,← split_iff,Offer.doc]



theorem formerFromFacts (q : Case) (id : Linked q)
    (time : Current q.initial q.a.doc q.view.known)
    (a : Attempt q.a q.view) (c : Attempt q.c q.view) (stock : Stock q.initial q.a) :
    previous q ∈ requests q ↔ ForPower q.a.doc q.view.known q.rolls ∧
      ¬ AgainstPower q.a.doc q.view.known q.rolls := by
  obtain ⟨ys,ok⟩ := mechanics _ _ _ a stock
  have verdict := reports_iff q.a.doc q.view.known q.rolls .yes
  rw [prior_iff,← first_iff]
  simp only [id,c,true_and,and_true]
  simp [first,id.2.2.2.2,acquire,(attempted_iff ..).mpr a,(current_iff ..).mpr time,ok]
  split <;> simp_all




theorem remedyAfterFailure (q : Case) (id : Linked q)
    (time : Current q.initial q.a.doc q.view.known) (a : Defect q.a q.view q.rolls)
    (c : Attempt q.c q.view) (stock : Stock q.initial q.c)
    (complete : reports q.c.doc q.view.known q.rolls = .no ∨
                reports q.c.doc q.view.known q.rolls = .yes) :
    first q = none ∧ previous q ∉ requests q ∧
    (direct q.c ∈ requests q ↔ second q = none) := by
  have m : direct q.a ∈ earlierRequests q := (personal_iff ..).mpr ⟨a,rfl⟩
  obtain ⟨ff,ws,answer⟩ := afterDenial q m id time c
  obtain ⟨ys,ok⟩ := mechanics (nextBook q.c.sale q.view.known q.initial.bonds) q.c q.view c stock
  rw [ws,answer,ok,personal_iff,personal_iff,← denied_iff]
  rcases complete with h|h <;>
    simp [ff,previous,direct,denied,(attempted_iff ..).mpr c,h]

end Dogma.Cession.SecondDisposition
