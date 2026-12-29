import Dogma.RestByRightGoods
import Dogma.CessionClassification




set_option autoImplicit false
namespace Dogma.Substitute.Receipt.RestByRight
open Cession (Right Share)
open Property (Book)

def linked (b : Bond) (d : Book) (h : History) :=
  match h.pact.portion with
  | none => d.asset.isNone && h.deed.isNone && !h.pact.goods.isEmpty
  | some (r,n) =>
    Foreign.cashBond r.b && r.b.creditor == b.debtor && r.b.key != b.key &&
    decide (0 < n ∧ n ≤ r.b.units) && d.asset.all (· == r) &&
    h.deed.all (fun (a : Deed) => a.x.right == r && tied h.pact b a)

def Linked (b : Bond) (d : Book) (h : History) : Prop :=
  match h.pact.portion with
  | none => d.asset = none ∧ h.deed = none ∧ h.pact.goods ≠ []
  | some (r,n) =>
    (r.b.conduct = .doAct ∧ ∃ k, r.b.object = .money k) ∧ r.b.creditor = b.debtor ∧
    r.b.key ≠ b.key ∧ 0 < n ∧ n ≤ r.b.units ∧
    (∀ c, d.asset = some c → c = r) ∧
    ∀ a, h.deed = some a → a.x.right = r ∧ Tied h.pact b a

theorem linked_iff (b d h) : linked b d h = true ↔ Linked b d h := by
  unfold linked Linked
  cases h.pact.portion with
  | none => cases d.asset <;> cases h.deed <;> cases h.pact.goods <;> simp [List.isEmpty]
  | some q =>
    cases d.asset <;> cases h.deed <;>
      simp [Foreign.cashBond_iff,Option.all,tied_iff,and_assoc]

def sources (b : Bond) (h : History) :=
  [b.source,h.pact.key] ++ (h.pact.portion.toList.map fun q => q.1.b.source) ++
  (h.deed.toList.map fun a => a.trace.receipt.uid) ++
  (h.hands.map fun u => u.trace.receipt.uid)

def signed (h : History) :=
  (h.library.filter fun p => p.key == h.pact.key) == [h.pact] &&
  Origin.concord (gathering h) && Many.distinct (h.votes.map Origin.Consent.actor) &&
  h.votes.all (fun w => decide (w.actor ∈ (gathering h).people))

def Signed (h : History) :=
  (h.library.filter fun p => p.key == h.pact.key) = [h.pact] ∧
  Origin.Agreed (gathering h) ∧ Many.Distinct (h.votes.map Origin.Consent.actor) ∧
  ∀ w ∈ h.votes, w.actor ∈ (gathering h).people

theorem signed_iff (h) : signed h = true ↔ Signed h := by
  simp [signed,Signed,Origin.concord_iff,Many.distinct_iff,List.all_eq_true,and_assoc]

def check (since : Moment) (b : Bond) (d : Book) (xs : List Bond) (h : History) :=
  d.debts == b::xs && Many.distinct (Property.keys d) && Many.distinct (sources b h) &&
  since.through h.pact.date && h.pact.debt == b.key && h.pact.giver == b.debtor &&
  h.pact.receiver == b.creditor && decide (0 < b.units) && h.pact.purpose == .substitute &&
  signed h && Many.distinct h.pact.goods && Many.distinct (h.hands.map objectOf) && linked b d h

def Admissible (since : Moment) (b : Bond) (d : Book) (xs : List Bond) (h : History) :=
  d.debts = b::xs ∧ Many.Distinct (Property.keys d) ∧ Many.Distinct (sources b h) ∧
  since.through h.pact.date = true ∧ h.pact.debt = b.key ∧ h.pact.giver = b.debtor ∧
  h.pact.receiver = b.creditor ∧ 0 < b.units ∧ h.pact.purpose = .substitute ∧
  Signed h ∧ Many.Distinct h.pact.goods ∧ Many.Distinct (h.hands.map objectOf) ∧ Linked b d h

theorem check_iff (since b d xs h) :
    check since b d xs h = true ↔ Admissible since b d xs h := by
  simp [check,Admissible,Many.distinct_iff,signed_iff,linked_iff,and_assoc]



def retained (asset : Option Right) (q : Position) :=
  match q.share with
  | none => asset
  | some s => if s.prior.b.units = 0 then none else some s.prior

structure Decision where
  concluded : Option Moment
  book : Book
  title : Position
  goods : List Key
  deriving DecidableEq, Repr

def Decision.acquired (z : Decision) := z.title.share.map Share.acquired

def view (b : Bond) (d : Book) (xs : List Bond) (h : History) (v : Standing) (t : Moment) :=
  let q := position d.asset v h.deed t
  let endAt := completion b d h v
  let closed := byTime t endAt
  Decision.mk (if closed then endAt else none)
    ⟨if closed then xs else d.debts, retained d.asset q⟩ q (acquiredGoods b h t)



def post (since : Moment) (b : Bond) (d : Book) (xs : List Bond) (h : History)
    (v : Standing) (t : Moment) : Option Decision :=
  if since.through t && check since b d xs h then some (view b d xs h v t) else none

theorem post_iff (since b d xs h v t z) :
    post since b d xs h v t = some z ↔
    since.through t = true ∧ Admissible since b d xs h ∧ view b d xs h v t = z := by
  simp [post,check_iff,and_assoc]

theorem fresh {since b d xs h} (w : Admissible since b d xs h) :
    b.key ∉ xs.map Bond.key := by
  have j := w.2.1
  rw [Property.keys,w.1,List.map_cons,List.cons_append] at j
  cases j with
  | cons n _ => exact fun k => n ((Joint.append ..).mpr (.inl k))



theorem discharged_iff (since b d xs h v t) :
    (∃ z, post since b d xs h v t = some z ∧ b.key ∉ z.book.debts.map Bond.key) ↔
    since.through t = true ∧ Admissible since b d xs h ∧ Provided b d h v t := by
  simp only [post_iff]
  constructor
  · rintro ⟨_,⟨u,w,rfl⟩,out⟩
    refine ⟨u,w,(completion_iff ..).mp ?_⟩
    cases e : byTime t (completion b d h v) with
    | true => rfl
    | false => simp [view,e,w.1] at out
  · rintro ⟨u,w,g⟩
    refine ⟨_,⟨u,w,rfl⟩,?_⟩
    simpa [view,(completion_iff ..).mpr g] using fresh w

theorem fate {since b d xs h v t z} (ok : post since b d xs h v t = some z) :
    (z.book.debts = xs ↔ Provided b d h v t) ∧
    (z.book.debts = b::xs ↔ ¬Provided b d h v t) ∧
    (z.concluded = none ↔ ¬Provided b d h v t) ∧
    (∀ u, z.concluded = some u ↔ completion b d h v = some u ∧ u.through t = true) := by
  obtain ⟨_,w,rfl⟩ := (post_iff ..).mp ok
  have ne : b::xs ≠ xs := by
    intro a
    have m := congrArg List.length a
    simp at m; omega
  rw [← completion_iff]
  cases e : completion b d h v with
  | none => simp [view,e,w.1,byTime,Option.any,ne]
  | some u =>
    cases g : u.through t <;>
      simp [view,e,w.1,byTime,Option.any,g,ne,Ne.symm ne]

theorem noNew {since b d xs h v t z} (ok : post since b d xs h v t = some z) :
    (∀ c ∈ z.book.debts, c ∈ d.debts) ∧
    (∀ c ∈ xs, c ∈ z.book.debts) ∧
    (b.key ∉ z.book.debts.map Bond.key ↔ Provided b d h v t) := by
  obtain ⟨_,w,rfl⟩ := (post_iff ..).mp ok
  rw [← completion_iff]
  cases e : byTime t (completion b d h v) <;> simp [view,w.1,e,fresh w]
  all_goals intros; simp_all

theorem noReplay {since b d xs h v t z} (ok : post since b d xs h v t = some z)
    (paid : Provided b d h v t) (s : Moment) (c : Bond) (same : c.key = b.key)
    (ys : List Bond) (g : History) (w : Standing) (u : Moment) :
    post s c z.book ys g w u = none := by
  cases a : post s c z.book ys g w u with
  | none => rfl
  | some y =>
    apply False.elim
    apply (noNew ok).2.2.mpr paid
    rw [((post_iff ..).mp a).2.1.1,← same]
    simp

theorem title_iff {since b d xs h v t z} (ok : post since b d xs h v t = some z) (s : Share) :
    z.title.share = some s ↔
    ∃ a, h.deed = some a ∧ a.x.move.date.through t = true ∧ Passed d.asset v a.x s := by
  obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
  exact position_iff ..



theorem agreedPart {since b d xs h v t z r n} (ok : post since b d xs h v t = some z)
    (req : h.pact.portion = some (r,n)) :
    b.key ∉ z.book.debts.map Bond.key ↔
    v.accord = true ∧ (∃ s, z.title.share = some s ∧ s.acquired.b.units = n) ∧
      h.pact.date.through t = true ∧ ∀ k ∈ h.pact.goods, k ∈ z.goods := by
  rw [(noNew ok).2.2]
  obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
  simp only [Provided,RightReceived,req,view,position_iff,acquired_iff]
  apply and_congr_right; intro _
  apply and_congr
  · constructor
    · rintro ⟨a,s,ha,dt,g,q⟩; exact ⟨s,⟨a,ha,dt,g⟩,q⟩
    · rintro ⟨s,⟨a,ha,dt,g⟩,q⟩; exact ⟨a,s,ha,dt,g,q⟩
  · apply and_congr_right; intro _
    exact ⟨fun f k k' => ⟨k',f k k'⟩,fun f k k' => (f k k').2⟩



theorem allocation {since b d xs h v t z s}
    (ok : post since b d xs h v t = some z) (got : z.title.share = some s) :
    ∃ a n, h.deed = some a ∧ h.pact.portion = some (a.x.right,n) ∧
      d.asset = some a.x.right ∧ a.x.right.b.creditor = b.debtor ∧
      s.prior = {a.x.right with b := {a.x.right.b with units := a.x.right.b.units - a.x.bargain.quantity}} ∧
      z.acquired = some {a.x.right with b := {a.x.right.b with creditor := b.creditor, units := a.x.bargain.quantity}} ∧
      z.book.asset = (if s.prior.b.units = 0 then none else some s.prior) ∧
      s.prior.b.units + s.acquired.b.units = a.x.right.b.units ∧
      s.source = a.trace.receipt.uid ∧ s.atDate = a.trace.receipt.time ∧
      (dispute a.x t).defeated = false := by
  obtain ⟨a,act,_,g⟩ := (title_iff ok s).mp got
  obtain ⟨_,⟨_,_,_,_,_,_,_,_,_,_,_,_,link⟩,rfl⟩ := (post_iff ..).mp ok
  unfold Linked at link
  cases e : h.pact.portion with
  | none => simp [e,act] at link
  | some pair =>
    obtain ⟨r,n⟩ := pair
    rw [e] at link
    obtain ⟨cash,old,_,_,_,_,bound⟩ := link
    obtain ⟨rfl,_,_,_,_,_,_,_,_,next,id,day,_⟩ := bound a act
    obtain ⟨left,right,total,_,source,date⟩ := balances g
    rw [next] at right
    refine ⟨a,n,act,rfl,g.1,old,left,?_,?_,total,source.trans id,date.trans day,
      (contractual a.x t ((Foreign.cashBond_iff ..).mpr cash)).2.1⟩
    · rw [Decision.acquired,got]; simp [right]
    · change retained d.asset (position d.asset v h.deed t) = _
      change (position d.asset v h.deed t).share = some s at got
      simp only [retained,got]

theorem noShare {since b d xs h v t z r n} (ok : post since b d xs h v t = some z)
    (req : h.pact.portion = some (r,n))
    (missing : h.deed = none ∨ d.asset = none ∨ v.cession = false) :
    z.title.share = none ∧ z.book.asset = d.asset ∧ z.book.debts = b::xs ∧
    z.concluded = none := by
  have no : z.title.share = none := by
    cases e : z.title.share with
    | none => rfl
    | some s =>
      obtain ⟨a,act,_,asset,c,_⟩ := (title_iff ok s).mp e
      rcases missing with j|j|j
      · simp [j] at act
      · simp [j] at asset
      · simp [j] at c
  have stay : ¬Provided b d h v t := by
    intro g
    obtain ⟨_,⟨s,w,_⟩,_⟩ := (agreedPart ok req).mp ((noNew ok).2.2.mpr g)
    simp [no] at w
  refine ⟨no,?_,(fate ok).2.1.mpr stay,(fate ok).2.2.1.mpr stay⟩
  obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
  change (position d.asset v h.deed t).share = none at no
  simp only [view,retained,no]

theorem badAccord {since b d xs h v t z} (ok : post since b d xs h v t = some z)
    (bad : v.accord = false) :
    z.book.debts = b::xs ∧ z.concluded = none ∧
    z.title = position d.asset {v with accord := true} h.deed t := by
  have kept : ¬Provided b d h v t := fun g => Bool.false_ne_true (bad.symm.trans g.1)
  refine ⟨(fate ok).2.1.mpr kept,(fate ok).2.2.1.mpr kept,?_⟩
  obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
  cases g : h.deed <;> simp [view,g,position,adjudicate]



def choices (p c : Evidence) : List Standing :=
  [⟨true,true⟩,⟨true,false⟩,⟨false,true⟩,⟨false,false⟩].filter
    (fun w : Standing => p.allows w.accord && c.allows w.cession)

theorem choices_iff (p c v) :
    v ∈ choices p c ↔ p.allows v.accord = true ∧ c.allows v.cession = true := by
  simp only [choices,List.mem_filter,Bool.and_eq_true]
  obtain ⟨a,b⟩ := v
  cases a <;> cases b <;> simp

def answers (since : Moment) (b : Bond) (d : Book) (xs : List Bond) (h : History)
    (p c : Evidence) (t : Moment) :=
  if since.through t && check since b d xs h then
    (choices p c).map (fun v => (v,view b d xs h v t))
  else []

theorem answers_iff (since b d xs h p c t v z) :
    (v,z) ∈ answers since b d xs h p c t ↔
    p.allows v.accord = true ∧ c.allows v.cession = true ∧
    post since b d xs h v t = some z := by
  unfold answers post
  split <;> simp [List.mem_map,choices_iff,and_assoc]
  constructor
  · rintro ⟨a,i,j,rfl,k⟩; exact ⟨i,j,k⟩
  · rintro ⟨i,j,k⟩; exact ⟨v,i,j,rfl,k⟩



def loan (s : Bilateral.History.DealFile) (d : Book) (xs : List Bond)
    (h : History) (v : Standing) (t : Moment) : Option Decision := do
  let b ← Bilateral.History.atIssue .exactAmount s h.pact.date
  if s.issue.time.earlier h.pact.date &&
      s.terms.any (fun a => decide (a.uid ∉ sources b h)) then
    post s.issue.time b d xs h v t
  else none

theorem loan_iff (s d xs h v t z) : loan s d xs h v t = some z ↔
    ∃ b, Bilateral.History.Origin .exactAmount s h.pact.date b ∧
      s.issue.time.earlier h.pact.date = true ∧
      (∃ a, s.terms = some a ∧ a.uid ∉ sources b h) ∧
      post s.issue.time b d xs h v t = some z := by
  simp only [loan,bind,Option.bind_eq_some,← Bilateral.History.origin_iff]
  apply exists_congr; intro b
  apply and_congr_right; intro _
  cases s.terms <;> simp [Option.any,and_assoc]
  split
  · next good => simp [good.1,good.2]
  · next bad => rw [← and_assoc]; simp [bad]


def outstanding (book : Book) (k : Key) :=
  ((book.debts.find? (fun b => b.key == k)).map Bond.units).getD 0

theorem principal {since b d xs h v t z} (ok : post since b d xs h v t = some z) :
    (outstanding z.book b.key = 0 ↔ Provided b d h v t) ∧
    (outstanding z.book b.key = b.units ↔ ¬Provided b d h v t) := by
  have w := ((post_iff ..).mp ok).2.1
  have pos := w.2.2.2.2.2.2.2.1
  have absent (ys : List Bond) (n : b.key ∉ ys.map Bond.key) :
      ys.find? (fun a => a.key == b.key) = none := by
    induction ys with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons,List.mem_cons,not_or] at n
      have different : (a.key == b.key) = false := by simp [Ne.symm n.1]
      simp [List.find?_cons,different,ih n.2]
  by_cases g : Provided b d h v t
  · simp [outstanding,(fate ok).1.mpr g,absent xs (fresh w),g,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos)]
  · simp [outstanding,(fate ok).2.1.mpr g,List.find?_cons,g,Nat.ne_of_gt pos]

def held (asset : Option Right) (person : Person) :=
  match asset with
  | none => 0
  | some r => if r.b.creditor = person then r.b.units else 0




theorem accounting {since b d xs h v t z r n} (ok : post since b d xs h v t = some z)
    (req : h.pact.portion = some (r,n)) (stock : d.asset = some r) :
    held z.book.asset b.debtor + held z.acquired b.creditor = r.b.units ∧
    (outstanding z.book b.key = 0 ↔
      v.accord = true ∧ v.cession = true ∧ held z.acquired b.creditor = n ∧
      ∀ k ∈ h.pact.goods, k ∈ z.goods) := by
  have spec := ((principal ok).1.trans (noNew ok).2.2.symm).trans (agreedPart ok req)
  have w := ((post_iff ..).mp ok).2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,link⟩ := w
  unfold Linked at link
  rw [req] at link
  obtain ⟨_,old,_,positive,_,_,bound⟩ := link
  rw [spec]
  cases got : z.title.share with
  | none =>
    have keep : z.book.asset = d.asset := by
      obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
      change (position d.asset v h.deed t).share = none at got
      simp [view,retained,got]
    simp [keep,Decision.acquired,got,stock,held,old,Ne.symm (Nat.ne_of_gt positive)]
  | some s =>
    obtain ⟨a,act,whenAt,pass⟩ := (title_iff ok s).mp got
    obtain ⟨eq,_,_,_,_,_,_,_,_,next,_,_,after,_⟩ := bound a act
    have time : h.pact.date.through t = true := by
      simp only [Moment.through_iff] at after whenAt ⊢
      omega
    obtain ⟨left,right,total,_⟩ := balances pass
    have addr : s.acquired.b.creditor = b.creditor := by rw [right]; exact next
    have here : s.prior.b.creditor = b.debtor := by rw [left]; exact eq.symm ▸ old
    have rest : z.book.asset = (if s.prior.b.units = 0 then none else some s.prior) := by
      obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
      change (position d.asset v h.deed t).share = some s at got
      simp [view,retained,got]
    have prior : held z.book.asset b.debtor = s.prior.b.units := by
      rw [rest]; split <;> simp_all only [held,here,if_true]
    rw [prior]
    simp [Decision.acquired,got,held,addr,pass.2.1,time,total,eq]

open Cession.Warranty (Finding reaches)
open Cession.Warranty.Classification (Request notes)






theorem absenceReview {since b d xs h v t z r n a s} (ok : post since b d xs h v t = some z)
    (req : h.pact.portion = some (r,n)) (empty : d.asset = none)
    (act : h.deed = some a) (nominal : Closing.pass a.x = .shifted s)
    (reached : a.x.move.date.through t = true)
    (fs : List Finding) (seen : Nat) (observed : t.day ≤ seen) (k : Key) :
    z.title = .absent ∧ z.acquired = none ∧ z.book.asset = none ∧
    outstanding z.book b.key = b.units ∧
    (Request.mk a.x.move b.creditor b.debtor (.foundational k) .invalid ∈
      notes a.x.move fs t.day seen [] false .broad .context ↔
      ∃ f ∈ fs, reaches a.x.move t.day seen f = true ∧ f.why = .foundational k) ∧
    s.acquired.b.units = a.x.bargain.quantity := by
  have blocked := noShare ok req (.inr (.inl empty))
  have title : z.title = .absent := by
    obtain ⟨_,_,rfl⟩ := (post_iff ..).mp ok
    simp [view,position,act,reached,adjudicate,empty]
  have written : Passed (some a.x.right) ⟨true,true⟩ a.x s :=
    (adjudicate_iff ..).mp (by simp [adjudicate,nominal,Position.share])
  have w := ((post_iff ..).mp ok).2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,link⟩ := w
  unfold Linked at link
  rw [req] at link
  obtain ⟨_,_,_,_,_,_,record⟩ := link
  obtain ⟨_,_,_,_,_,_,_,_,old,next,_⟩ := record a act
  have day : a.x.move.date.day ≤ t.day := by rw [Moment.through_iff] at reached; omega
  refine ⟨title,by simp [Decision.acquired,blocked.1],blocked.2.1.trans empty,
    (principal ok).2.mpr ((fate ok).2.1.mp blocked.2.2.1),?_,?_⟩
  · rw [← old,← next]
    exact (Cession.Warranty.Classification.accounted a.x.move fs t.day seen [] false
      .broad .context (.foundational k) day observed).trans (by
        simp [Cession.Warranty.appears,Cession.Warranty.shift])
  · rw [(balances written).2.1]

end Dogma.Substitute.Receipt.RestByRight
