import Dogma.RetainedRight
import Dogma.CessionConsent

set_option autoImplicit false
namespace Dogma.Backing.Return.RetainedRight
open Obligations.Security

def accept (e : Item Delivery) : Entry :=
  ⟨e,some ⟨e.what.recipient,e.what.forKey,e.uid,.yes⟩⟩

def add (f : File) (e : Item Delivery) : File := {f with rows := f.rows ++ [accept e]}

theorem posted_add (xs : List Entry) (e : Item Delivery) :
    posted (xs ++ [accept e]) = posted xs ++ [e] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    unfold posted at *
    rw [List.cons_append,List.filter,List.filter]
    split <;> simp [ih]

def credit (b : Bond) (t : Moment) (e : Item Delivery) :=
  if e.time.through t = true ∧ b.direct e = true then e.what.units else 0

theorem volume_add (b t xs e) :
    volume b t (xs ++ [e]) = volume b t xs + credit b t e := by
  induction xs with
  | nil => simp [volume,credit]
  | cons a xs ih => rw [List.cons_append,volume,ih,volume,Nat.add_assoc]

theorem change {v f s e x y} (before : Law v (request f s) x)
    (after : Law v (request (add f e) s) y) :
    y.taken = x.taken + credit (issue s.link.main) f.cut e ∧
    y.back = x.back + credit s.link.main f.cut e := by
  obtain ⟨_,a,b⟩ := (counted_iff ..).mp before.1
  obtain ⟨_,c,d⟩ := (counted_iff ..).mp after.1
  rw [←a,←b,←c,←d]
  simp only [request,received,paid,add,posted_add,volume_add,and_self]

theorem positionOf {v f s x} (h : Law v (request f s) x) :
    x.debt = AssetReturn.origin (request f s) (x.taken - x.back) := by
  have d := (AssetReturn.duty_iff ..).mpr h.2.2.1
  obtain ⟨_,a,b⟩ := (counted_iff ..).mp h.1
  unfold AssetReturn.duty at d
  split at d
  · rw [a,b] at d
    exact (Option.some.inj d).symm
  · contradiction



theorem unrelated {v f s e x y} (before : Law v (request f s) x)
    (after : Law v (request (add f e) s) y) (same : y.applies = x.applies)
    (out : ¬ Qualifies s.link.main e) (inc : ¬ Qualifies (issue s.link.main) e) :
    y = x := by
  have delta := change before after
  simp [credit,direct_iff,out,inc] at delta
  have p : y.debt = x.debt := by
    rw [positionOf before,positionOf after,delta.1,delta.2]
    rfl
  have z : y.cover = x.cover := by
    rw [←(protection_iff ..).mpr after.2.2.2.2,←(protection_iff ..).mpr before.2.2.2.2,p,same]
    rfl
  have o : y.subject = x.subject := after.1.1.trans before.1.1.symm
  cases x
  cases y
  exact Report.mk.injEq .. |>.mpr ⟨o,delta.1,delta.2,p,same,z⟩

theorem otherObject {v f s e x y} (before : Law v (request f s) x)
    (after : Law v (request (add f e) s) y) (same : y.applies = x.applies)
    (diff : e.what.object ≠ s.link.main.object) : y = x := by
  exact unrelated before after same (fun q => diff q.2.2.1.2.2.2.1.symm)
    (fun q => diff q.2.2.1.2.2.2.1.symm)

def flip (f : File) := {f with first := f.second, second := f.first}



theorem flip_iff (v f a b) :
    (b,a) ∈ evaluate v (flip f) ↔ (a,b) ∈ evaluate v f := by
  have rev (g : File) (h : Frame g) : Frame (flip g) := by
    obtain ⟨u,t,ok,k,d,s,x,y,r,w⟩ := h
    exact ⟨u,t,ok,Ne.symm k,d.symm,s.symm,y,x,w,r⟩
  rw [evaluate_iff,evaluate_iff]
  exact ⟨fun ⟨g,y,x⟩ => ⟨rev _ g,x,y⟩, fun ⟨g,x,y⟩ => ⟨rev _ g,y,x⟩⟩



theorem partialReturn {v f a b c d e}
    (before : (a,b) ∈ evaluate v f) (after : (c,d) ∈ evaluate v (add f e))
    (same : d.applies = b.applies) (time : e.time.through f.cut = true)
    (back : Qualifies f.first.link.main e) :
    c.subject = a.subject ∧ c.taken = a.taken ∧ c.back = a.back + e.what.units ∧
    c.debt.balance + e.what.units = a.debt.balance ∧
    c.rights.restitute + e.what.units = a.rights.restitute ∧ d = b := by
  obtain ⟨g,ha,hb⟩ := (evaluate_iff ..).mp before
  obtain ⟨_,hc,hd⟩ := (evaluate_iff ..).mp after
  have diff := differentKeys g e back.2.1
  have second := unrelated hb hd same diff.1 diff.2
  have no : ¬ Qualifies (issue f.first.link.main) e :=
    fun q => ha.2.2.1.1.2.1 (back.2.2.1.1.trans q.2.2.1.1.symm)
  have h := change ha hc
  simp [credit,time,direct_iff,back,no] at h
  have old := accounts ha
  have now := accounts hc
  refine ⟨hc.1.1.trans ha.1.1.symm,h.1,h.2,by omega,?_,second⟩
  rw [old.1,now.1]
  simp only
  omega

theorem byLimit {v r x cap} (h : Law v r x)
    (yes : x.applies = true) (cur : Current (adjust v x.debt r.note.conditions) x.debt)
    (dep : (adjust v x.debt r.note.conditions).method ≠ .independentGuarantee)
    (lim : r.note.conditions.principalLimit = some cap) :
    (∀ n, x.cover = .accessory .restitution n ↔
      0 < n ∧ n = min (x.taken - x.back) cap) ∧
    (x.cover = .absent ↔ x.taken = x.back ∨ cap = 0) := by
  have a := accounts h
  have bal : x.debt.balance = x.taken - x.back := by omega
  have lc : (adjust v x.debt r.note.conditions).principalLimit = some cap := by
    cases v <;> simp [adjust,a.2.1,lim]
  have form (n) : x.cover = .accessory .restitution n ↔
      0 < n ∧ n = min (x.taken - x.back) cap := by
    rw [h.2.2.2.2.1,←amount_iff]
    simp only [yes,cur,dep,a.2.1,true_and,budget,lc,Option.elim,bal]
    rw [and_iff_right dep]
    exact and_congr Iff.rfl eq_comm
  refine ⟨form,?_⟩
  constructor
  · intro no
    have k := form (min (x.taken - x.back) cap)
    rw [no] at k
    simp at k
    omega
  · intro z
    cases eq : x.cover with
    | absent => rfl
    | independentTerms => exact False.elim (dep (h.2.2.2.2.2.mp eq).2.2)
    | accessory k n =>
      have u := (onlyReturn h eq).1
      subst k
      have p := (form n).mp eq
      omega




open Cession (Right Share Move Split Matches)
open Cession.Votes (Facts Permitted)

def movement (r : Right) (e : Item Delivery) : Move :=
  ⟨e.uid,r.b.deal,r.b.key,r.b.debtor,e.what.giver,e.what.recipient,e.time⟩

def shares (r : Right) (e : Item Delivery) (facts : Facts) : Option Share :=
  let m := movement r e
  if e.what.object == .right r.b.key && Cession.inspect r m e.time == .pass &&
      Cession.Votes.features r m e.what.units facts then
    some (Cession.splitAt r m e.what.units)
  else none

theorem shares_iff (r e facts p) :
    shares r e facts = some p ↔
    e.what.object = .right r.b.key ∧ Matches r (movement r e) ∧
    0 < r.b.units ∧ r.char = .ordinary ∧
    Permitted r (movement r e) e.what.units facts ∧
    Split r (movement r e) e.what.units p := by
  have through : (movement r e).date.through e.time = true := by simp [movement,Moment.through]
  simp [shares,Cession.pass_iff,through,Cession.Votes.features_iff,Cession.split_iff,and_assoc]




theorem returnShare {v f a b c d e r facts p}
    (before : (a,b) ∈ evaluate v f) (after : (c,d) ∈ evaluate v (add f e))
    (same : d.applies = b.applies) (time : e.time.through f.cut = true)
    (back : Qualifies f.first.link.main e) (qty : r.b.units = a.debt.balance)
    (checked : shares r e facts = some p) :
    a.subject = .right r.b.key ∧ c.subject = a.subject ∧
    r.b.creditor = a.debt.debtor ∧
    p.prior = {r with b := {r.b with units := c.debt.balance}} ∧
    p.acquired = {r with b := {r.b with creditor := a.debt.creditor,units := e.what.units}} ∧
    p.source = e.uid ∧ p.atDate = e.time ∧ c.rights.contractual = 0 := by
  obtain ⟨obj,matchR,_,_,_,old,new,id,date⟩ := (shares_iff ..).mp checked
  obtain ⟨subj,_,_,amt,_⟩ := partialReturn before after same time back
  have src := ((evaluate_iff ..).mp before).2.1
  obtain ⟨_,_,_,deb,cred,_⟩ := src.2.2.1
  obtain ⟨_,_,⟨payer,receiver,_,item,_⟩,_⟩ := back
  have left : r.b.units - e.what.units = c.debt.balance := by omega
  have next : (movement r e).next = a.debt.creditor := receiver.symm.trans cred.symm
  rw [left] at old
  rw [next] at new
  exact ⟨src.1.1.trans (item.trans obj),subj,
    matchR.2.2.2.1.trans (payer.symm.trans deb.symm),old,new,id,date,(noContract after).1⟩

end Dogma.Backing.Return.RetainedRight
