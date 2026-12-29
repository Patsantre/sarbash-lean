import Dogma.ConductPartsPurpose
import Dogma.Recipient
import Dogma.ThirdWays



set_option autoImplicit false
namespace Dogma.ConductParts
open Faith.Particular Faith.Particular.Purpose





def recipient (s : Series) (f : Recipient.File) (e : Quality.Event) :=
  if f.bond == s.order.claim && Trace.ordered s.acts && decide (e ∈ s.rows) &&
      (Recipient.towards f e.act).direct e.act then
    some (Recipient.arrives f e.act, Recipient.atSource .author f e.act)
  else none

theorem recipient_iff (s f e a p) :
    recipient s f e = some (a,p) ↔ f.bond = s.order.claim ∧
      Trace.Admissible s.acts ∧ e ∈ s.rows ∧ Qualifies (Recipient.towards f e.act) e.act ∧
      (a = true ↔ Recipient.Attained f e.act) ∧
      (p = true ↔ Recipient.Protected .author f e.act) := by
  have truth (x y : Bool) : (y = true ↔ x = true) ↔ x = y :=
    ⟨fun h => ((Bool.eq_iff_iff ..).mpr h).symm,fun h => (Bool.eq_iff_iff ..).mp h.symm⟩
  rw [← Recipient.arrives_iff,← Recipient.source_iff,truth,truth]
  simp [recipient,Trace.ordered_iff,direct_iff,
    and_assoc]

theorem directOnly {s : Series} {e : Quality.Event} (m : e ∈ s.rows)
    (other : e.act.what.recipient ≠ s.order.claim.creditor) : exact s = false := by
  rw [← Bool.not_eq_true,exact_iff]
  exact fun h => other (h.2.2.1 e m).1.2.2.1.2.1.symm


def pair (s : Series) : Faith.Participation :=
  let b := s.order.claim
  ⟨b.deal,b.debtor,b.creditor,.obligation⟩

def regard (s : Series) (who other : Person) :=
  Faith.duty (pair s) Faith.writer .performing who other .regard

theorem regard_iff (s who other) :
    regard s who other = true ↔ Faith.Counterparts (pair s) who other := by
  simp [regard,Faith.duty_iff,Faith.Covered,pair]

theorem outsider (s : Series) (who x : Person) (l : x ≠ s.order.claim.debtor)
    (r : x ≠ s.order.claim.creditor) : regard s who x = false := by
  rw [← Bool.not_eq_true,regard_iff]
  simp [Faith.Counterparts,pair,l,r]



def arrangement (s : Series) : Third.Arrangement :=
  let b := s.order.claim
  ⟨b.deal,b.debtor,b.creditor,0,b.object⟩

def grounds (s : Series) (gs : List (Item Third.Grant)) (p d : Person)
    (t : Moment) (k : Third.Source) :=
  Third.Ways.cited (arrangement s) gs p d t k

theorem grounds_iff (s gs p d t k g) :
    (∃ ys, grounds s gs p d t k = some ys ∧ g ∈ ys) ↔
    s.order.claim.debtor ≠ s.order.claim.creditor ∧ Trace.Admissible gs ∧ g ∈ gs ∧
    g.time.through t = true ∧ g.what.basis = k ∧
    p ≠ s.order.claim.debtor ∧ p ≠ s.order.claim.creditor ∧
    Third.Designated (arrangement s) p d g := by
  rw [grounds,Third.Ways.cited_iff,Moment.through_iff]
  rfl



theorem separate_ground {s gs p d t k g} (h : ∃ ys, grounds s gs p d t k = some ys ∧ g ∈ ys) :
    regard s d p = false := by
  obtain ⟨_,_,_,_,_,a,b,_⟩ := (grounds_iff ..).mp h
  exact outsider s d p a b




theorem roles {s r} (l : Aligned s r) (f : formal r = true) :
    r.packet.main.fromParty = s.order.claim.creditor ∧
    r.packet.main.toParty = r.cover.document.parties.guarantor ∧
    regard s r.packet.main.fromParty s.order.claim.debtor = true ∧
    regard s r.packet.main.fromParty r.packet.main.toParty = false ∧
    Faith.duty ⟨r.packet.main.guarantee,r.packet.main.fromParty,r.packet.main.toParty,.obligation⟩
      Faith.writer .performing r.packet.main.fromParty r.packet.main.toParty .regard = true := by
  obtain ⟨_,_,_,_,ne,_,_,_,_,_,_,_,_,bank,_,who,nd,nc,_⟩ :=
    ((formal_iff r false).mp f).2
  change r.packet.main.fromParty = r.cover.secured.creditor at who
  change r.packet.main.toParty ≠ r.cover.secured.debtor at nd
  change r.packet.main.toParty ≠ r.cover.secured.creditor at nc
  refine ⟨who.trans (congrArg Bond.creditor l.1.symm),bank.symm,?_,?_,?_⟩
  · rw [regard_iff]
    simp [pair,Faith.Counterparts,l.1,who,ne]
  · apply outsider <;> rwa [l.1]
  · simp [Faith.duty_iff,Faith.Counterparts,Faith.Covered,who,Ne.symm nc]



theorem independent_check {s r m a d bad} (h : (a,d,bad) ∈ joined s r m) :
    complete s r.cover.arose = true ∧ formal r = true ∧
    Guarantee.Call.paperwork r.cover.document r.cover.sending.filing r.packet = true ∧
    d = false := by
  obtain ⟨l,x,_,k,v,_,_,defense⟩ := (strict_iff ..).mp h
  have f := (formal_iff ..).mpr ⟨k,v⟩
  obtain ⟨_,_,_,_,ne,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨u,c,_⟩,_⟩ := v
  refine ⟨(complete_iff ..).mpr ⟨?_,⟨u,?_⟩,x,l.2.2.2.1⟩,f,
    ((Guarantee.Review.check_iff ..).mp ((filing_iff ..).mp k).1).1,defense⟩
  · rwa [l.1]
  · rwa [l.1]



theorem actors {s r m a d bad} (h : (a,d,bad) ∈ joined s r m) :
    ∀ e ∈ s.rows, e.act.what.giver = s.order.claim.debtor ∧
      e.act.what.recipient = r.packet.main.fromParty ∧
      e.act.what.giver ≠ r.packet.main.fromParty ∧
      regard s r.packet.main.fromParty e.act.what.giver = true := by
  obtain ⟨l,x,_,_⟩ := (joined_iff ..).mp h
  obtain ⟨pay,f,_⟩ := independent_check h
  have ne := ((complete_iff ..).mp pay).1
  obtain ⟨who,_,duty,_⟩ := roles l f
  intro e m
  obtain ⟨_,_,⟨u,v,_⟩,_⟩ := (x.2.2.1 e m).1
  exact ⟨u.symm,v.symm.trans who.symm,by rwa [← u,who],by rwa [← u]⟩



theorem purpose_evidence {s r} (l : Aligned s r) (x : Exact s) (t : Before s r)
    (f : formal r = true) (e : Evidence) :
    Evidence.conclude (joined s r (.evidence e)) (fun z => z.2.2) = e := by
  rw [joint_formula,(aligned_iff ..).mpr l,(byCall_iff ..).mpr ⟨x,t⟩,f]
  cases e <;> rfl



theorem excess {s r m q g a d bad}
    (h : (q,g,a,d,bad) ∈ observe s r m) (extra : 0 < a.extra) :
    q = false ∧ joined s r m = [] := by
  obtain ⟨l,hr,_,b⟩ := (observe_iff ..).mp h
  have n : byCall s r = false := by
    rw [← Bool.not_eq_true,byCall_iff]
    rintro ⟨x,t⟩
    have eq := (balance_iff ..).mpr b.2.2.2.2.1
    have y := (atDemand l x t g).symm.trans eq
    rw [← y] at extra
    exact Nat.not_lt_zero _ extra
  have z : q = byCall s r := (Bool.eq_iff_iff ..).mpr (hr.trans (byCall_iff ..).symm)
  exact ⟨z.trans n,by simp [joined,n]⟩

end Dogma.ConductParts
