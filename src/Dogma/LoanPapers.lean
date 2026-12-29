import Dogma.LoanReceipt




set_option autoImplicit false
namespace Dogma.Bilateral.History.Papers
open Receipt

structure Entry where
  paid : Item Delivery
  papers : Documents
  answer : Option Reply
  deriving Repr, DecidableEq

structure File where
  deal : DealFile
  part : Extent
  mode : Receipt.Mode
  cut : Moment
  deriving Repr, DecidableEq

def history (f : File) (xs : List (Item Delivery)) (e : Entry) : History :=
  ⟨f.deal,xs,e.paid,f.cut⟩

def visible (t : Moment) (e : Entry) :=
  e.answer.filter fun a => a.address.whenAt.through t

structure Report where
  duty : Checked
  seen : Need
  mentioned : Option Key
  handed : Option Key
  atReply : Option Moment
  delivered : Option Key
  claimed : Option Key
  deriving Repr, DecidableEq

def hand (s : Scene) (a : Reply) : Option Key :=
  if (fulfilled s a).original then s.paper.map DebtPaper.number else none

theorem hand_iff (s a k) : hand s a = some k ↔
    (Directed s a.address ∧ Returned s a) ∧ ∃ p, s.paper = some p ∧ p.number = k := by
  simp only [hand,← original_iff]
  cases (fulfilled s a).original <;> cases s.paper <;> simp



def sent (s : Scene) (a : Reply) := physical s a

def received (s : Scene) (a : Reply) : Option Key :=
  if sent s a then s.paper.map DebtPaper.number else none

theorem received_iff (s a k) : received s a = some k ↔
    a.address.sender=s.b.creditor ∧ a.address.recipient=s.b.debtor ∧
    s.transfer.time.through a.address.whenAt=true ∧ a.address.whenAt.through s.cut=true ∧
    Returned s a ∧ ∃ p, s.paper=some p ∧ p.number=k := by
  have h : received s a = some k ↔ sent s a=true ∧ ∃ p, s.paper=some p ∧ p.number=k := by
    cases t : sent s a <;> cases m : s.paper <;> simp [received,t,m]
  simp [h,sent,physical_iff,and_assoc]

theorem completedHand (s a k) (ok : hand s a=some k) : received s a=some k := by
  obtain ⟨⟨⟨_,_,u,v,q,t⟩,j⟩,p⟩ := (hand_iff ..).mp ok
  exact (received_iff ..).mpr ⟨u,v,q,t,j,p⟩



def statedNumber (a : Reply) :=
  a.returned.bind fun z => if z.original then some z.number else none

def describe (h : History) (e : Entry) (z : Checked) : Report :=
  let s := scene h z.state e.papers
  let a := visible h.cut e
  let status := (a.map (fulfilled s)).getD ⟨false,false,false⟩
  ⟨z,status,e.papers.original.map DebtPaper.number,a.bind (hand s),
   a.map (fun r => r.address.whenAt),a.bind (received s),a.bind statedNumber⟩

def one (f : File) (xs : List (Item Delivery)) (e : Entry) :=
  let h := history f xs e
  (review f.part h e.papers f.mode).map (describe h e)

def ReadAt (f : File) (xs : List (Item Delivery)) (e : Entry) (r : Report) :=
  let h := history f xs e
  let s := scene h r.duty.state e.papers
  Linked f.part h r.duty.state ∧ Required s f.mode r.duty.need ∧
    document r.duty.state.base e.paid s.request = r.duty.additional ∧
    describe h e r.duty = r

theorem one_iff (f xs e r) : one f xs e = some r ↔ ReadAt f xs e r := by
  have a (n : Option Checked) (g : Checked → Report) :
      n.map g = some r ↔ ∃ z, n = some z ∧ g z = r := by
    cases n <;> simp
  simp only [one,a,review_iff,ReadAt]
  constructor
  · rintro ⟨z,⟨w,k,m⟩,rfl⟩
    exact ⟨w,k,m,rfl⟩
  · rintro ⟨w,k,m,y⟩
    exact ⟨r.duty,⟨w,k,m⟩,y⟩

theorem assertion (f xs e r k) (ok : one f xs e=some r) :
    r.claimed=some k ↔ ∃ a, visible f.cut e=some a ∧
      ∃ z, a.returned=some z ∧ z.original=true ∧ z.number=k := by
  conv => lhs; rw [← ((one_iff ..).mp ok).2.2.2]
  change (visible f.cut e).bind statedNumber = some k ↔ _
  simp [statedNumber,Option.bind_eq_some]

theorem handSeen (f xs e r k) (ok : one f xs e = some r) (back : r.handed = some k) :
    r.mentioned = some k ∧ r.seen.original = true ∧
    ∃ a, visible f.cut e = some a ∧ Directed (scene (history f xs e) r.duty.state e.papers) a.address ∧
      Returned (scene (history f xs e) r.duty.state e.papers) a := by
  have a := ((one_iff ..).mp ok).2.2.2
  rw [← a] at back ⊢
  change (visible f.cut e).bind (hand (scene (history f xs e) r.duty.state e.papers)) = some k at back
  obtain ⟨v,c,b⟩ : ∃ a, visible f.cut e = some a ∧ hand (scene (history f xs e) r.duty.state e.papers) a = some k := Option.bind_eq_some.mp back
  obtain ⟨⟨d,q⟩,p,w,n⟩ := (hand_iff (scene (history f xs e) r.duty.state e.papers) v k).mp b
  have x : e.papers.original = some p := by
    change e.papers.original.filter _ = some p at w
    cases j : e.papers.original <;> simp [j,Option.filter] at w
    exact congrArg some w.2
  change e.papers.original.map DebtPaper.number = some k ∧
    (((visible f.cut e).map (fulfilled (scene (history f xs e) r.duty.state e.papers))).getD _).original = true ∧ _
  rw [x,c]
  exact ⟨congrArg some n,(original_iff (scene (history f xs e) r.duty.state e.papers) v).mpr ⟨d,q⟩,v,rfl,d,q⟩

theorem seenDelivery (f xs e r k) (ok : one f xs e=some r) :
    r.delivered=some k ↔ ∃ a, visible f.cut e=some a ∧
      received (scene (history f xs e) r.duty.state e.papers) a=some k := by
  have d := ((one_iff ..).mp ok).2.2.2
  conv => lhs; rw [← d]
  exact Option.bind_eq_some

theorem handDelivered (f xs e r k) (ok : one f xs e=some r) (a : r.handed=some k) :
    r.delivered=some k := by
  apply (seenDelivery _ _ _ _ _ ok).mpr
  have d := ((one_iff ..).mp ok).2.2.2
  rw [← d] at a
  change (visible f.cut e).bind (hand (scene (history f xs e) r.duty.state e.papers))=some k at a
  obtain ⟨v,w,h⟩ := Option.bind_eq_some.mp a
  exact ⟨v,w,completedHand _ _ _ h⟩

theorem signedAt (f xs e r) (ok : one f xs e = some r) :
    r.seen.signed = true ↔
      ∃ a, visible f.cut e = some a ∧
        signed f.part (history f xs e) e.papers f.mode a = some true := by
  let h := history f xs e
  have a := (one_iff ..).mp ok
  have q : review f.part h e.papers f.mode = some r.duty :=
    (review_iff ..).mpr ⟨a.1,a.2.1,a.2.2.1⟩
  conv => lhs; lhs; rw [← a.2.2.2]
  unfold signed
  rw [show history f xs e = h from rfl]
  simp only [q,describe,show h.cut = f.cut from rfl]
  cases visible f.cut e <;> simp

end Dogma.Bilateral.History.Papers
