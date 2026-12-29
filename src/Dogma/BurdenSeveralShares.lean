import Dogma.BurdenSeveral




set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Plural.BurdenSeveral
open External.Schedule ShareBack Fraction Insolvent
open Rational (Outcome remains)

structure Sheet where
  people : List Person
  original : Ratio
  gone : Ratio
  increment : Ratio
  each : Ratio
  deriving DecidableEq, Repr

def back (a : Dossier) (p : Person) := receivedBack (origin a.r) a.cut p
def returned (a : Dossier) := back a a.endOf.openFor
def prior (a : Dossier) (p : Person) := before (book a) p



def figures (a : Dossier) : Sheet :=
  let f := origin a.r
  let w := Rational.failed (book a) a.cut
  ⟨Risk.left f w,Expense.unit a.r,Rational.lost (book a) a.cut,
    Risk.extra f w,Risk.finalShare f w⟩

def divide (a : Dossier) := if ready a then some (figures a) else none

def burden (a : Dossier) (p : Person) :=
  (divide a).bind fun z => if p ∈ z.people then some z.each else none

def check (a : Dossier) (p : Person) :=
  if p ≠ a.r.payer ∧ prior a p * (Expense.names a.r).length ≤ (Expense.duty a.r).face
  then (burden a p).map (Rational.repay (book a) a.cut p)
  else none

def claim (a : Dossier) (p : Person) :=
  (check a p).bind fun l => if 0 < (remains l).total then some (remains l) else none



structure Allocation (a : Dossier) (z : Sheet) : Prop where
  people : z.people = (Expense.names a.r).filter (· != a.endOf.openFor)
  original : z.original = Expense.unit a.r
  lossCount : z.gone.count = (Expense.names a.r).length
  loss : z.gone.total + returned a * z.gone.count = (Expense.duty a.r).face
  fraction : z.increment.count = z.gone.count * z.people.length
  spread : z.increment.total = z.gone.total
  count : z.each.count + 1 = (Expense.names a.r).length
  total : z.each.total + returned a = (Expense.duty a.r).face

theorem people_eq (a : Dossier) :
    (figures a).people = (Expense.names a.r).filter (· != a.endOf.openFor) := by
  change (others a.endOf.openFor (equalTable (Expense.names a.r) 1)).map Prod.fst = _
  generalize Expense.names a.r = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold others equalTable at *
    cases u : x != a.endOf.openFor <;> simp [List.filter,u,ih]

theorem member (a p) :
    p ∈ (figures a).people ↔ p ∈ Expense.names a.r ∧ p ≠ a.endOf.openFor :=
  Risk.membership (origin a.r) (Rational.failed (book a) a.cut) p

theorem distinctFilter {xs : List Person} (h : Many.Distinct xs) (f : Person → Bool) :
    Many.Distinct (xs.filter f) := by
  induction h with
  | nil => exact .nil
  | cons m _ ih =>
    rw [List.filter]
    split
    · exact .cons (fun e => m (List.mem_filter.mp e).1) ih
    exact ih

theorem survivors {a : Dossier} (h : Grounds a) :
    Many.Distinct (figures a).people ∧
    (figures a).people.length + 1 = (Expense.names a.r).length ∧
    0 < (figures a).people.length ∧ a.r.payer ∈ (figures a).people := by
  have f : Frame (Expense.duty a.r) :=
    ((JointDuty.determined_iff ..).mp h.ordinary.1.1.1).1
  have i := (member a a.r.payer).mpr ⟨h.ordinary.1.1.2.2.1,Ne.symm (dates h).1⟩
  have table := (computed (Expense.names a.r) 1).1
  have n := ShareBack.count (equalTable (Expense.names a.r) 1) a.endOf.openFor
    (by rw [table]; exact f.1) (by rw [table]; exact (dates h).2.1)
  refine ⟨by rw [people_eq]; exact distinctFilter f.1 _,?_,?_,i⟩
  · change ((others a.endOf.openFor (equalTable (Expense.names a.r) 1)).map Prod.fst).length+1=_
    rw [List.length_map,n]
    simp [equalTable]
  · cases u : (figures a).people with
    | nil => rw [u] at i; contradiction
    | cons => exact Nat.zero_lt_succ _

theorem calculated {a : Dossier} (h : Grounds a) : Allocation a (figures a) := by
  have n := (survivors h).2.1
  exact ⟨people_eq _,rfl,rfl,Nat.sub_add_cancel h.bound,rfl,rfl,n,
    (Risk.combined _ _ _ _ n h.bound).2⟩

theorem ratio {x y : Ratio} (t : x.total=y.total) (n : x.count=y.count) : x=y := by
  cases x; cases y; exact Ratio.mk.injEq .. |>.mpr ⟨t,n⟩

theorem oneSheet {a : Dossier} {z y : Sheet} (h : Allocation a z) (k : Allocation a y) :
    z=y := by
  have ps := h.people.trans k.people.symm
  have den := h.lossCount.trans k.lossCount.symm
  have lost := h.loss.trans k.loss.symm
  rw [den] at lost
  have amt := Nat.add_right_cancel lost
  have incr := ratio (h.spread.trans (amt.trans k.spread.symm))
    (h.fraction.trans (by rw [den,ps,k.fraction]))
  have fin := ratio (Nat.add_right_cancel (h.total.trans k.total.symm))
    (Nat.add_right_cancel (h.count.trans k.count.symm))
  have orig := h.original.trans k.original.symm
  have same := ratio amt den
  cases z; cases y
  simp only [Sheet.mk.injEq]
  exact ⟨ps,orig,same,incr,fin⟩

theorem divide_iff (a z) : divide a=some z ↔ Grounds a ∧ Allocation a z := by
  rw [divide,ite_some_none_eq_some,ready_iff]
  exact ⟨fun ⟨h,e⟩ => ⟨h,e ▸ calculated h⟩,fun ⟨h,k⟩ => ⟨h,oneSheet (calculated h) k⟩⟩



theorem initial_iff (a z) : divide a=some z ↔
    Expense.initial a.r a.endOf.openFor=some z.original ∧
    continuation a=true ∧ Allocation a z := by
  rw [divide_iff]
  constructor
  · rintro ⟨g,k⟩
    have c := (ready_iff a).mpr g
    exact ⟨k.original.symm ▸ (originalShare g).1,(Bool.and_eq_true ..).mp c |>.2,k⟩
  rintro ⟨i,c,k⟩
  have ord := ((Expense.eligible ..).mp i).1
  exact ⟨(ready_iff a).mp ((Bool.and_eq_true ..).mpr ⟨(Expense.ordinary ..).mpr ord,c⟩),k⟩

theorem burden_iff (a p q) : burden a p=some q ↔
    Grounds a ∧ p ∈ Expense.names a.r ∧ p ≠ a.endOf.openFor ∧
    q.total + returned a = (Expense.duty a.r).face ∧
    q.count + 1 = (Expense.names a.r).length := by
  simp only [burden,Option.bind_eq_some,divide,ite_some_none_eq_some,ready_iff]
  constructor
  · rintro ⟨_,⟨h,rfl⟩,i,rfl⟩
    have k := calculated h
    exact ⟨h,((member ..).mp i).1,((member ..).mp i).2,k.total,k.count⟩
  rintro ⟨h,i,e,t,n⟩
  have k := calculated h
  exact ⟨_,⟨h,rfl⟩,(member ..).mpr ⟨i,e⟩,ratio (Nat.add_right_cancel (k.total.trans t.symm))
    (Nat.add_right_cancel (k.count.trans n.symm))⟩

theorem conserved {a z} (h : divide a=some z) :
    Many.Distinct z.people ∧ a.r.payer ∈ z.people ∧
    (∀ p, p ∈ z.people ↔ burden a p=some z.each) ∧
    0 < z.gone.count ∧ 0 < z.each.count ∧ 0 < z.increment.count ∧
    z.each.count=z.people.length ∧
    z.original.total * z.each.count + z.increment.total = z.each.total * z.original.count ∧
    z.each.total * z.people.length + returned a * z.each.count =
      (Expense.duty a.r).face * z.each.count := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  obtain ⟨v,n,m,i⟩ := survivors g
  have e := oneSheet (calculated g) k
  subst z
  have b : 0 < (Expense.names a.r).length := by omega
  refine ⟨v,i,?_,b,m,Nat.mul_pos b m,rfl,(Risk.combined _ _ _ _ n g.bound).1,?_⟩
  · intro p
    rw [burden,h]
    simp
  · have len : (figures a).people.length = (figures a).each.count := rfl
    rw [len,←Nat.add_mul,k.total]

structure Statement (a : Dossier) (p : Person) (l : Outcome) : Prop where
  grounds : Grounds a
  member : p ∈ Expense.names a.r
  other : p ≠ a.r.payer
  live : p ≠ a.endOf.openFor
  earlier : prior a p * (Expense.names a.r).length ≤ (Expense.duty a.r).face
  lossCount : l.gone.count = (Expense.names a.r).length
  loss : l.gone.total + returned a * l.gone.count = (Expense.duty a.r).face
  count : l.whole.count + 1 = (Expense.names a.r).length
  total : l.whole.total + returned a = (Expense.duty a.r).face
  account : Balances l.whole.total (back a p * l.whole.count) l.parts

theorem check_iff (a p l) : check a p=some l ↔ Statement a p l := by
  unfold check
  split
  · rename_i ok
    constructor
    · intro h
      obtain ⟨q,u,rfl⟩ := Option.map_eq_some.mp h
      obtain ⟨g,m,e,b,n⟩ := (burden_iff ..).mp u
      exact ⟨g,m,ok.1,e,ok.2,rfl,(calculated g).loss,n,b,(settle_iff ..).mp rfl⟩
    intro k
    have lsum := (calculated k.grounds).loss.trans k.loss.symm
    have den : (figures a).gone.count=l.gone.count := k.lossCount.symm
    rw [den] at lsum
    have lost : Rational.lost (book a) a.cut=l.gone := ratio (Nat.add_right_cancel lsum) den
    refine Option.map_eq_some.mpr ⟨l.whole,(burden_iff ..).mpr
      ⟨k.grounds,k.member,k.live,k.total,k.count⟩,?_⟩
    have paid := (settle_iff ..).mpr k.account
    change Outcome.mk (Rational.lost (book a) a.cut) l.whole
      (settle l.whole.total (back a p * l.whole.count)) = l
    rw [lost,paid]
  · rename_i bad
    exact iff_of_false (by simp) (fun k => bad ⟨k.other,k.earlier⟩)

theorem claim_iff (a p q) : claim a p=some q ↔
    ∃ l, Statement a p l ∧ 0 < l.parts.openAmount ∧ q=⟨l.parts.openAmount,l.whole.count⟩ := by
  simp only [claim,Option.bind_eq_some,check_iff,ite_some_none_eq_some,remains]
  exact exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => eq_comm



theorem outstanding_iff {a z} (h : divide a=some z) (p q) :
    claim a p=some q ↔ p∈z.people ∧ p≠a.r.payer ∧
      prior a p * z.original.count ≤ z.original.total ∧
      0<q.total ∧ q.total + back a p * z.each.count = z.each.total ∧
      q.count=z.each.count := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have mem : p∈z.people ↔ p∈Expense.names a.r ∧ p≠a.endOf.openFor := by
    rw [k.people]; simp [List.mem_filter]
  rw [claim_iff,mem,k.original]
  constructor
  · rintro ⟨l,s,v,rfl⟩
    have same : l.whole=z.each :=
      ratio (Nat.add_right_cancel (s.total.trans k.total.symm))
        (Nat.add_right_cancel (s.count.trans k.count.symm))
    refine ⟨⟨s.member,s.live⟩,s.other,s.earlier,v,?_,show l.whole.count=z.each.count from congrArg Ratio.count same⟩
    obtain ⟨b,c,e⟩ := s.account
    rw [←same]
    change l.parts.openAmount + back a p * l.whole.count = l.whole.total
    omega
  rintro ⟨⟨i,d⟩,other,priorBound,v,b,c⟩
  refine ⟨⟨z.gone,z.each,⟨back a p * z.each.count,q.total,0⟩⟩,
    ⟨g,i,other,d,priorBound,k.lossCount,k.loss,k.count,k.total,?_⟩,v,ratio rfl c⟩
  exact ⟨(Nat.add_comm _ _).trans b,rfl,Or.inr rfl⟩

theorem excluded (a : Dossier) (p : Person)
    (k : p=a.r.payer ∨ p=a.endOf.openFor ∨ p ∉ Expense.names a.r) :
    check a p=none ∧ claim a p=none := by
  cases e : check a p with
  | none => exact ⟨rfl,by simp [claim,e]⟩
  | some l =>
    have h := (check_iff ..).mp e
    exact (k.elim h.other (fun b => b.elim h.live (fun f => f h.member))).elim

theorem payer {a z} (h : divide a=some z) :
    burden a a.r.payer=some z.each ∧ claim a a.r.payer=none ∧
    burden a a.endOf.openFor=none ∧ claim a a.endOf.openFor=none := by
  obtain ⟨_,m,e,_⟩ := conserved h
  refine ⟨(e _).mp m,(excluded _ _ (.inl rfl)).2,?_,(excluded _ _ (.inr (.inl rfl))).2⟩
  cases k : burden a a.endOf.openFor with
  | none => rfl
  | some q => exact (((burden_iff ..).mp k).2.2.1 rfl).elim



theorem noSubstitution {a p l} (h : check a p=some l) (x y : Nat)
    (gone : l.whole.total+x=(Expense.duty a.r).face)
    (received : l.parts.credited+l.parts.extra=y*l.whole.count) :
    x=back a a.endOf.openFor ∧ y=back a p := by
  have g := (check_iff ..).mp h
  have den := (survivors g.grounds).2
  have pos : 0 < l.whole.count := by have := g.count; omega
  exact ⟨Nat.add_left_cancel (gone.trans g.total.symm),
    Nat.mul_right_cancel pos (received.symm.trans g.account.2.1)⟩

theorem fromReceipts {a : Dossier} (h : Grounds a) (p : Person)
    (m : p ∈ Expense.names a.r) :
    back a p = repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut
      (a.receipts.map Receipt.row) := by
  rw [h.verified.same]
  change repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut a.r.internal = repaid _ _ _ _ _ (a.r.internal.filter (used a))
  generalize a.r.internal = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases v : used a e with
    | true => simp only [List.filter,v,repaid,ih]
    | false =>
      have z : fromStep (origin a.r) a.cut p e = 0 := by
        apply Nat.eq_zero_of_not_pos
        intro pos
        have fact : used a e=true := List.any_eq_true.mpr ⟨p,m,decide_eq_true pos⟩
        rw [v] at fact
        contradiction
      change ShareBack.contribution (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut e=0 at z
      simp only [List.filter,v,repaid,z,Nat.zero_add,ih]

theorem positiveRow {a : Dossier} (p : Person) (v : 0 < back a p) :
    ∃ e ∈ a.r.internal, 0 < fromStep (origin a.r) a.cut p e := by
  have eq : units (stream (origin a.r) a.cut p a.r.internal) = back a p := exactSum ..
  rw [←eq] at v
  cases j : stream (origin a.r) a.cut p a.r.internal with
  | nil => rw [j] at v; contradiction
  | cons y ys =>
    obtain ⟨e,m,k,_⟩ := (originOf (origin a.r) a.cut p a.r.internal y).mp
      (by rw [j]; exact .head _)
    exact ⟨e,m,k⟩



def HasPayment (a : Dossier) (q : Person) : Prop :=
    ∃ w∈a.receipts, w.duty=Expense.duty a.r ∧ w.proof=.yes ∧
      w.row ∈ a.r.internal ∧ w.row.deal=(Expense.duty a.r).deal ∧
      w.row.what.which=(Expense.duty a.r).key ∧ a.r.x.asOf.earlier w.row.time=true ∧
      w.row.time.through a.cut=true ∧ w.row.time.through w.known=true ∧
      w.known.through a.seen=true ∧ (q=a.endOf.openFor →
        w.row.time.earlier a.endOf.closing.when=true) ∧
      ∃ n,0<n ∧ w.row.what.act=.paid q a.r.payer (Expense.duty a.r).object n

theorem payment_iff {a : Dossier} (g : Grounds a) (q : Person) :
    HasPayment a q ↔ 0 < back a q := by
  constructor
  · rintro ⟨w,m,_,_,r,_,_,_,_,_,_,_,n,_,act⟩
    have usedRow : w.row ∈ posted a := by
      rw [←g.verified.same]
      exact List.mem_map.mpr ⟨w,m,rfl⟩
    obtain ⟨p,_,v⟩ := List.any_eq_true.mp (List.mem_filter.mp usedRow).2
    have h : 0 < fromStep (origin a.r) a.cut p w.row := of_decide_eq_true v
    have eq := (Passive.Act.paid.inj (act.symm.trans (actualSlip _ _ _ _ h).1)).1
    subst p
    change 0 < repaid (Expense.duty a.r) a.r.payer q a.r.x.asOf a.cut a.r.internal
    generalize a.r.internal=es at r ⊢
    induction es with
    | nil => contradiction
    | cons e es ih =>
      rw [repaid]
      rcases List.mem_cons.mp r with k|rest
      · subst e; exact Nat.add_pos_left h _
      · exact Nat.add_pos_right _ (ih rest)
  intro pos
  obtain ⟨e,m,v⟩ := positiveRow q pos
  obtain ⟨act,d,i,t,c,_,u,w,y,r,f,z,b,yes⟩ := witnessed g m v
  subst e
  exact ⟨w,y,f,yes,m,d,i,t,c,z,b,u,_,v,act⟩



theorem loss_iff {a z} (h : divide a=some z) :
    z.gone.total < z.original.total ↔ HasPayment a a.endOf.openFor := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have pos := (conserved h).2.2.2.1
  have eq : z.gone.total + back a a.endOf.openFor * z.gone.count = z.original.total := by
    rw [k.original]; exact k.loss
  rw [payment_iff g,←eq]
  constructor
  · intro b
    exact Nat.pos_of_ne_zero (fun zero => by simp [zero] at b)
  · intro b; have := Nat.mul_pos b pos; omega

theorem net_iff {a p l} (h : check a p=some l) :
    (remains l).total < l.whole.total ↔ HasPayment a p := by
  have s := (check_iff ..).mp h
  have d := (survivors s.grounds).2
  have den : 0<l.whole.count := by have := s.count; omega
  have n : 2 ≤ (Expense.names a.r).length := by omega
  have face : 0 < (Expense.duty a.r).face :=
    (((JointDuty.determined_iff ..).mp s.grounds.ordinary.1.1.1).1).2.2.2
  have bound : returned a * (Expense.names a.r).length ≤ (Expense.duty a.r).face :=
    s.grounds.bound
  have limit := Nat.mul_le_mul_left (returned a) n
  rw [Nat.mul_two] at limit
  have whole : 0 < l.whole.total := by have := s.total; omega
  rw [payment_iff s.grounds]
  change l.parts.openAmount < l.whole.total ↔ _
  obtain ⟨f,i,z⟩ := s.account
  constructor
  · intro b
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.zero_mul] at i
    omega
  · intro b; have := Nat.mul_pos b den; omega



theorem changed {a p l} (h : check a p=some l) (q : Person)
    (k : (q=a.endOf.openFor ∧ l.gone.total≠(Expense.duty a.r).face) ∨
      (q=p ∧ (remains l).total≠l.whole.total)) :
    HasPayment a q := by
  have g := (check_iff ..).mp h
  have pos : 0 < back a q := by
    apply Nat.pos_of_ne_zero
    intro zero
    rcases k with ⟨rfl,k⟩|⟨rfl,k⟩
    · exact k (by simpa only [returned,zero,Nat.zero_mul,Nat.add_zero] using g.loss)
    obtain ⟨b,e,_⟩ := g.account
    rw [zero,Nat.zero_mul] at e
    exact k (show l.parts.openAmount = l.whole.total by omega)
  exact (payment_iff g.grounds q).mpr pos

theorem prior_le {a : Dossier} (g : Grounds a) (p : Person) :
    prior a p ≤ back a p := by
  have step (e : Passive.Step) :
      fromStep (origin a.r) a.endOf.closing.when p e ≤ fromStep (origin a.r) a.cut p e := by
    have next : e.time.through a.endOf.closing.when=true → e.time.through a.cut=true := by
      have bound := g.closed.2.1
      simp only [Moment.through_iff] at bound ⊢
      omega
    cases k : e.time.through a.endOf.closing.when with
    | false => cases j : e.what.act <;> simp [fromStep,ShareBack.contribution,k,j]
    | true => cases j : e.what.act <;> simp [fromStep,ShareBack.contribution,k,j,next k]
  change repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.endOf.closing.when a.r.internal ≤
    repaid (Expense.duty a.r) a.r.payer p a.r.x.asOf a.cut a.r.internal
  generalize a.r.internal=es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.add_le_add (step e) ih



theorem noPayments {a z} (h : divide a=some z) (empty : a.receipts=[]) (p) :
    z.gone=z.original ∧
    (claim a p=some z.each ↔ p∈z.people ∧ p≠a.r.payer) := by
  obtain ⟨g,k⟩ := (divide_iff ..).mp h
  have zero (q) (m : q∈Expense.names a.r) : back a q=0 := by
    rw [fromReceipts g q m,empty]; rfl
  have noX : returned a=0 := zero _ (dates g).2.1
  have same : z.gone=z.original := by
    apply ratio
    · rw [k.original]
      simpa only [noX,Nat.zero_mul,Nat.add_zero] using k.loss
    · rw [k.original]; exact k.lossCount
  have size := (conserved h).2.2.1 p
  refine ⟨same,?_⟩
  constructor
  · intro r
    obtain ⟨l,s,_⟩ := (claim_iff ..).mp r
    rw [k.people,List.mem_filter]
    exact ⟨⟨s.member,(bne_iff_ne ..).mpr s.live⟩,s.other⟩
  rintro ⟨m,d⟩
  have due := (size.mp m)
  obtain ⟨_,i,j,_⟩ := (burden_iff ..).mp due
  have bound : prior a p=0 := Nat.eq_zero_of_le_zero ((zero p i) ▸ prior_le g p)
  have pos : 0<z.each.total := by
    have eq := k.total
    rw [noX,Nat.add_zero] at eq
    rw [eq]
    exact (((JointDuty.determined_iff ..).mp g.ordinary.1.1.1).1).2.2.2
  apply (claim_iff ..).mpr
  have pay := zero p i
  refine ⟨⟨z.gone,z.each,⟨0,z.each.total,0⟩⟩,
    ⟨g,i,d,j,by simp [bound],k.lossCount,k.loss,k.count,k.total,?_⟩,pos,rfl⟩
  simp [Balances,pay]

end Dogma.Plural.BurdenSeveral
