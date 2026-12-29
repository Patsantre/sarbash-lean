import Dogma.IncomeCapResult


set_option autoImplicit false
namespace Dogma.IncomeCap
open Personal Personal.Promise Personal.Promise.Triangle
open Backing.Schedule (Plan)

def Report.amount (a : Report) := (a.request.map Suit.qty).getD 0

theorem bounds (w p t xs a) (h : hear w p t xs = some a) :
    a.amount = capped w.creditor.signed.terms.limit a.exposed ∧
    a.amount ≤ a.exposed ∧ a.exposed ≤ a.account.openAmount ∧
    (a.request = none ↔ a.exposed = 0) ∧
    (∀ r, a.request = some r → 0 < r.qty) := by
  obtain ⟨n,f,bal,_,_,_,rq⟩ := sound _ _ _ _ _ h
  have le : a.exposed ≤ a.account.openAmount := by
    rw [← (settle_iff ..).mpr bal]
    exact within_price _ _ _ _ _ _ f.2.2.2.1 f.2.2.2.2
  cases e : a.request with
  | none =>
    have z : a.exposed = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro k
      have g := (rq _).mpr ⟨k,rfl⟩
      rw [e] at g
      contradiction
    simp [Report.amount,e,z,capped]
  | some r =>
    obtain ⟨pos,v⟩ := (rq r).mp e
    have eq : r.qty = capped w.creditor.signed.terms.limit a.exposed := by rw [v]
    have lim : w.creditor.signed.terms.limit.getD 1 ≠ 0 := by
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,nz⟩ := f.1
      exact nz
    have good : 0 < r.qty := by
      rw [eq]
      cases l : w.creditor.signed.terms.limit <;> simp [l,capped] at lim ⊢ <;> omega
    have sm : r.qty ≤ a.exposed := by rw [eq]; exact Nat.min_le_left ..
    simp only [Report.amount,e,Option.map,Option.getD]
    exact ⟨eq,sm,le,by simp [Nat.ne_of_gt pos],by intro q hq; cases hq; exact good⟩

theorem ledger (w p t xs a d face) (h : hear w p t xs = some a)
    (s : w.creditor.sheet.target = .only d face) :
    let x := volume p.price t (towards d xs)
    let y := volume p.price t (elsewhere d xs)
    Named p d face ∧ Allocated p t xs d face x y ∧ Trace.Admissible (xs.map Posting.receipt) ∧
    a.exposed = face - x ∧ a.account.openAmount = a.exposed + (p.price.units - face - y) := by
  obtain ⟨n,⟨_,_,hist,r,q⟩,bal,_⟩ := sound _ _ _ _ _ h
  rw [s] at q
  obtain ⟨name,x,y,g,e⟩ := q
  have total := (counted _ _ _ _ _ _ _ g).2
  simp only [(received_iff ..).mpr g.2.2.1,(received_iff ..).mpr g.2.2.2.1]
  refine ⟨name,g,by rw [g.1]; exact hist.2.2.2.2.1,e,?_⟩
  rw [← (settle_iff ..).mpr bal,e,← (received_iff ..).mpr r]
  exact total


theorem unique_posting (xs : Journal) (ok : Trace.Admissible (xs.map Posting.receipt))
    (e f : Posting) (he : e ∈ xs) (hf : f ∈ xs)
    (id : e.receipt.uid = f.receipt.uid) : e = f := by
  induction xs with
  | nil => cases he
  | cons x xs ih =>
    cases ok with
    | cons _ _ tail sep =>
      rcases List.mem_cons.mp he with rfl|m
      · rcases List.mem_cons.mp hf with rfl|n
        · rfl
        exact False.elim ((sep _ (List.mem_map.mpr ⟨f,n,rfl⟩)).1 id)
      rcases List.mem_cons.mp hf with rfl|n
      · exact False.elim ((sep _ (List.mem_map.mpr ⟨e,m,rfl⟩)).1 id.symm)
      exact ih tail m n



theorem unselected (w p q t v xs ys a b d face)
    (h : hear w p t xs = some a) (k : hear w q v ys = some b)
    (s : w.creditor.sheet.target = .only d face)
    (same : volume p.price t (towards d xs) = volume q.price v (towards d ys)) :
    a.exposed = b.exposed ∧ a.request = b.request := by
  have l := (ledger _ _ _ _ _ _ _ h s).2.2.2.1
  have m := (ledger _ _ _ _ _ _ _ k s).2.2.2.1
  have u : a.exposed = b.exposed := by rw [l,same,m]
  obtain ⟨_,f,_,_,_,_,ra⟩ := sound _ _ _ _ _ h
  obtain ⟨_,g,_,_,_,_,rb⟩ := sound _ _ _ _ _ k
  have price : p.price = q.price := f.1.2.2.1.symm.trans g.1.2.2.1
  have coin : p.currency = q.currency := by
    have hp : p.price.object = .money p.currency := f.2.2.1.2.1
    have hq : q.price.object = .money q.currency := g.2.2.1.2.1
    rw [price,hq] at hp
    exact (Object.money.inj hp).symm
  simp only [Claim,price,coin,u] at ra rb
  refine ⟨u,?_⟩
  cases z : a.request with
  | some r => exact ((rb r).mpr ((ra r).mp z)).symm
  | none =>
    cases y : b.request with
    | none => rfl
    | some r => exact z.symm.trans ((ra r).mpr ((rb r).mp y))

def asPrice (w : Papers) : Papers :=
  {w with creditor := {w.creditor with sheet := {w.creditor.sheet with target := .price}},
          surety := {w.surety with sheet := {w.surety.sheet with target := .price}}}



theorem contrast (w p t xs a d face) (h : hear w p t xs = some a)
    (s : w.creditor.sheet.target = .only d face)
    (lim : w.creditor.signed.terms.limit = some face) :
    let x := volume p.price t (towards d xs)
    let y := volume p.price t (elsewhere d xs)
    ∃ b, hear (asPrice w) p t xs = some b ∧
      b.account = a.account ∧ b.limit = a.limit ∧ b.effective = a.effective ∧
      a.amount = face - x ∧ b.amount = min a.account.openAmount face ∧ a.amount ≤ b.amount ∧
      (a.amount < b.amount ↔ 0 < x ∧ face + y < p.price.units) := by
  obtain ⟨_,alloc,_,a1,a2⟩ := ledger _ _ _ _ _ _ _ h s
  have ax := alloc.2.2.2.2.1
  have ay := alloc.2.2.2.2.2
  have ca := (bounds _ _ _ _ _ h).1
  obtain ⟨c,i,z,u,old,_,rfl⟩ := (computed ..).mp h
  let v := asPrice w
  have hb : hear v p t xs = some (report v z z.account.openAmount) := by
    apply (computed ..).mpr
    simp only [attached,Bool.and_eq_true,beq_iff_eq] at c
    exact ⟨by simp [attached,v,asPrice,c.1,← c.2],i,z,_,old,rfl,rfl⟩
  have cb := (bounds _ _ _ _ _ hb).1
  refine ⟨_,hb,rfl,rfl,rfl,?_⟩
  change (report v z z.account.openAmount).amount =
    capped w.creditor.signed.terms.limit (report w z u).account.openAmount at cb
  simp only [lim,capped,Option.getD] at ca cb
  omega



theorem fixedCopy (w v p q t u xs ys a b)
    (h : hear w p t xs = some a) (k : hear v q u ys = some b)
    (common : w.creditor = v.creditor ∨ w.surety = v.surety) :
    a.sheet = b.sheet ∧ a.limit = b.limit ∧ p.price = q.price ∧
    p.signatures.draft = q.signatures.draft := by
  obtain ⟨_,f,_,s,_,l,_⟩ := sound _ _ _ _ _ h
  obtain ⟨_,g,_,s',_,l',_⟩ := sound _ _ _ _ _ k
  obtain ⟨c,r,i,_,_,_,_,j,_⟩ := f.1
  obtain ⟨c',r',i',_,_,_,_,j',_⟩ := g.1
  rw [s,s',l,l',← i,← i',← r,← r']
  rcases common with e|e
  · rw [e]; simp
  rw [c,c',j,j',e]; simp

def cut (p : Plan) (t : Moment) : Plan :=
  {p with paid := p.paid.filter fun e => e.time.through t}

def seen (xs : Journal) (t : Moment) := xs.filter fun e => e.receipt.time.through t



def asOf (w : Papers) (p : Plan) (t : Moment) (xs : Journal) :=
  hear w (cut p t) t (seen xs t)

theorem asOf_iff (w p t xs a) : asOf w p t xs = some a ↔
    Answer w (cut p t) t (seen xs t) a := hear_iff ..

theorem later_payment (w p t xs e) (future : e.receipt.time.through t = false) :
    asOf w {p with paid := p.paid ++ [e.receipt]} t (xs ++ [e]) = asOf w p t xs := by
  have tail {α : Type} (f : α → Bool) (x : α) (z : f x = false) (l : List α) :
      (l ++ [x]).filter f = l.filter f := by
    induction l with
    | nil => simp [List.filter,z]
    | cons b bs ih => simp [List.filter,ih]
  simp only [asOf,cut,seen,tail (fun x : Item Delivery => x.time.through t) e.receipt future,
    tail (fun x : Posting => x.receipt.time.through t) e future]




def succession (w v : Papers) (p : Plan) :=
  attached w p && Agreed.accepts w.deed p (date v.deed) &&
  (date w.deed).earlier (date v.deed) &&
  w.creditor.sheet.revision != v.creditor.sheet.revision &&
  w.creditor.signed.terms.deed == v.creditor.signed.terms.deed &&
  w.creditor.signed.terms.third == v.creditor.signed.terms.third &&
  match w.creditor.sheet.target with
  | .price => true
  | .only d a => (d == p.first && a == p.part) || (d == p.last && a == p.price.units - p.part)

def Follows (w v : Papers) (p : Plan) : Prop :=
  Signed w p (date v.deed) ∧ (date w.deed).earlier (date v.deed) = true ∧
  w.creditor.sheet.revision ≠ v.creditor.sheet.revision ∧
  w.creditor.signed.terms.deed = v.creditor.signed.terms.deed ∧
  w.creditor.signed.terms.third = v.creditor.signed.terms.third ∧
  match w.creditor.sheet.target with
  | .price => True
  | .only d a => Named p d a

theorem succession_iff (w v p) : succession w v p = true ↔ Follows w v p := by
  cases e : w.creditor.sheet.target <;>
    simp [succession,Follows,← signed_iff,e,Named,and_assoc]

def change (w v : Papers) (p : Plan) (t : Moment) (xs : Journal) :=
  if (date v.deed).through t then
    if succession w v p then asOf v p t xs else none
  else asOf w p t xs

theorem change_iff (w v p t xs a) : change w v p t xs = some a ↔
    ((date v.deed).through t = false ∧ Answer w (cut p t) t (seen xs t) a) ∨
    ((date v.deed).through t = true ∧ Follows w v p ∧ Answer v (cut p t) t (seen xs t) a) := by
  cases d : (date v.deed).through t <;> cases s : succession w v p <;>
    simp [change,d,← succession_iff,s,asOf_iff]

end Dogma.IncomeCap
