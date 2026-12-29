import Dogma.HolderCoincidence
import Dogma.InternalMoney




set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Plural.HolderCoincidence
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open ShareBack Contract
open External.Schedule.Expense (Request names duty size othersDue)

def award (b : Record) := (inspect b).bind Payout.Answer.internal
def cash (b : Record) := (award b).bind fun
  | .ordinary s => some s
  | .agreed _ _ => none
def claim (b : Record) (p : Person) :=
  (cash b).bind fun s => if p∈s.people then some s.each else none

structure Grounds (b : Record) : Prop where
  fit : Fit b
  payment : ∀ ys, Within (rows b.r) ys → Paid b.r ys
  money : ∃ k, (duty b.r).object=.money k
  cost : b.r.expense=.yes
  complete : b.r.full=.yes
  ordered : Trace.Admissible b.r.internal
  first : ∀ e∈b.r.internal, insideTransfer (duty b.r) b.r.x.asOf e=false
  separate : Payout.Separate b.r

def Ordinary (b : Record) := Grounds b ∧ ∀ d, ¬Expense.Applies b.r d

theorem ready_iff (b) :
    Fit b ∧ Payout.ready b.r (book b.r (rows b.r))=true ↔ Grounds b := by
  simp only [Payout.ready,Bool.and_eq_true,beq_iff_eq,Foreign.money_iff,Trace.ordered_iff,
    List.all_eq_true,Bool.not_eq_true',Payout.separate_iff,and_assoc]
  constructor
  · rintro ⟨g,u,m,c,d,i,f,s⟩
    exact ⟨g,fun ys p => (full_iff g ys).mp (by rw [←invariant g p,u]),m,c,d,i,f,s⟩
  intro h
  exact ⟨h.fit,(full_iff h.fit _).mpr (h.payment _ (original _)),h.money,h.cost,
    h.complete,h.ordered,h.first,h.separate⟩



private theorem terms (r l u) :
    Payout.settle r l=some u ↔ Payout.ready r l=true ∧ Payout.Allowed r u := by
  constructor
  · intro h
    unfold Payout.settle at h
    split at h
    · rename_i yes
      refine ⟨yes,?_⟩
      split at h
      · rename_i no
        cases h
        exact ⟨(Payout.noText ..).mp no,rfl⟩
      · split at h
        · rename_i one
          obtain ⟨z,e,rfl⟩ := Option.map_eq_some.mp h
          exact ⟨(Expense.unique ..).mp one,e⟩
        contradiction
    contradiction
  rintro ⟨yes,a⟩
  rw [Payout.settle,if_pos yes]
  cases u with
  | ordinary s =>
    obtain ⟨t,rfl⟩ := a
    rw [(Payout.noText ..).mpr t]
  | agreed d z =>
    obtain ⟨t,e⟩ := a
    simp only [Payout.selected t,(Expense.unique ..).mpr t,if_true,e,Option.map]

theorem award_iff (b u) : award b=some u ↔ Grounds b ∧ Payout.Allowed b.r u := by
  have a : award b=some u ↔ Fit b ∧ Payout.settle b.r (book b.r (rows b.r))=some u := by
    cases h : check b <;> simp [award,inspect,h,←check_iff,answer]
  rw [a,terms,←and_assoc,ready_iff]

theorem agreed_iff (b d xs) :
    award b=some (.agreed d (.costs xs)) ↔ Grounds b ∧ Expense.Sole b.r d ∧
      ∃ ys zs, d.terms=.price ys ∧ Named.Same (names b.r) ys zs ∧
        ∃ us, Agrees (duty b.r) .payers (some zs) us ∧ others b.r.payer us=xs := by
  simp only [award_iff,Payout.Allowed,usually_cash]
  simp only [Terms.set.injEq, ShareBack.bill_iff]
  simp [accord,names,others]

theorem cash_iff (b s) : cash b=some s ↔ Ordinary b ∧ s=Payout.shares b.r := by
  have e : cash b=some s ↔ award b=some (.ordinary s) := by
    cases h : award b with
    | none => simp [cash,h]
    | some a => cases a <;> simp [cash,h]
  rw [e,award_iff,Payout.Allowed,Ordinary,and_assoc]

theorem claim_iff (b p q) : claim b p=some q ↔ Ordinary b ∧
    p∈names b.r ∧ p≠b.r.payer ∧ q.total=(duty b.r).face ∧ q.count=(names b.r).length := by
  cases q
  simp [claim,Option.bind_eq_some,cash_iff,Payout.shares,Expense.othersDue,List.mem_filter,
    ite_some_none_eq_some,Expense.unit,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem integer_iff (b p n) : (claim b p).bind Ratio.integer=some n ↔
    Ordinary b ∧ p∈names b.r ∧ p≠b.r.payer ∧ n*(names b.r).length=(duty b.r).face := by
  simp only [Option.bind_eq_some,claim_iff,Plural.integer_iff]
  constructor
  · rintro ⟨q,⟨a,i,k,t,c⟩,_,e⟩
    exact ⟨a,i,k,by rw [←c,←t,e]⟩
  rintro ⟨a,i,k,e⟩
  exact ⟨Expense.unit b.r,⟨a,i,k,rfl,rfl⟩,Nat.zero_lt_succ _,e⟩

theorem oneShare {b s} (h : cash b=some s) :
    Many.Distinct s.people ∧ s.people.length+1=(names b.r).length ∧
    s.ownPart=s.each ∧ s.ownPart.total+s.together.total=(duty b.r).face*s.each.count ∧
    (∀ p,claim b p=some s.each ↔ p∈names b.r ∧ p≠b.r.payer) ∧
    claim b b.r.payer=none := by
  obtain ⟨⟨g,_⟩,rfl⟩ := (cash_iff ..).mp h
  have f : Frame (duty b.r) := ((JointDuty.determined_iff ..).mp g.fit.solidary).1
  have d : Many.Distinct (names b.r) := f.1
  have a : (othersDue b.r).length+1=(names b.r).length := by
    have aux (xs : List Person) (k : Many.Distinct xs) :
        (xs.filter (fun p => p != b.r.payer)).length +
          (if b.r.payer∈xs then 1 else 0)=xs.length := by
      induction k with
      | nil => rfl
      | @cons p ps fresh _ ih =>
        by_cases e : b.r.payer=p
        · subst p
          simp [fresh,List.filter] at *
          omega
        simp [List.filter,e,(bne_iff_ne ..).mpr (Ne.symm e)] at *
        omega
    simpa only [g.fit.payer,if_true] using aux _ d
  refine ⟨distinctFilter d (fun p => p != b.r.payer),a,rfl,?_,?_,?_⟩
  · change (duty b.r).face+(duty b.r).face*(othersDue b.r).length=
      (duty b.r).face*(names b.r).length
    rw [←a,Nat.mul_succ,Nat.add_comm]
  · intro p
    simp [claim,h,Payout.shares,Expense.othersDue,List.mem_filter,ite_some_none_eq_some]
  simp [claim,h,Payout.shares,Expense.othersDue,List.mem_filter]

theorem filled {b} (g : Grounds b) (ys) (p : Within (rows b.r) ys) :
    book b.r ys=Payout.filled b.r := by
  rw [←invariant g.fit p]
  have w := (full_iff g.fit _).mpr (g.payment _ (original _))
  have c := conserved g.fit (rows b.r)
  dsimp only at c
  apply (Payout.Ledger.mk.injEq ..).mpr
  exact ⟨rfl,w,show (book b.r (rows b.r)).byOthers=0 by omega,
    show (book b.r (rows b.r)).unpaid=0 by omega⟩

theorem recourse_iff (b p n) :
    (inspect b=some ⟨Payout.filled b.r,some (.ordinary (Payout.shares b.r))⟩ ∧
     (claim b p).bind Ratio.integer=some n) ↔
    Ordinary b ∧ p∈names b.r ∧ p≠b.r.payer ∧ n*(names b.r).length=(duty b.r).face := by
  refine ⟨fun h => (integer_iff ..).mp h.2,fun h => ⟨?_,(integer_iff ..).mpr h⟩⟩
  have a := (award_iff b (.ordinary (Payout.shares b.r))).mpr ⟨h.1.1,h.1.2,rfl⟩
  unfold award at a
  obtain ⟨v,u,k⟩ := Option.bind_eq_some.mp a
  have eq := ((inspect_iff ..).mp u).2.2 _ (original _)
  rw [u,←eq]
  rw [←eq] at k
  simp only [answer,filled h.1.1 _ (original _)] at k ⊢
  rw [k]

theorem oldClaim {b} (g : Fit b) (s : Trace.Admissible (rows b.r)) (p : Person) :
    award b=Payout.award b.r ∧ claim b p=Payout.claim b.r p := by
  simp only [award,Payout.award,claim,Payout.claim,cash,Payout.cash,old g s,and_self]
  exact ⟨trivial,rfl⟩



theorem covered {b} (g : Grounds b) {ys} (p : Within (rows b.r) ys)
    (d k : Person) (m : about b.r.x.c d k=true) :
    ∃ n, ticks b.r.x.c d k=some n ∧
      Portion.amount (Payout.own b.r) allIn n
        (ys.filter (External.pool b.r.x.c d k))=n := by
  have h := g.fit
  have i := ((endpoints ..).mp m).2
  have a : about b.r.x.c b.r.payer k=true := (endpoints ..).mpr ⟨h.payer,i⟩
  have paid (j) (v : j∈Payout.rights b.r) :
      taken b.r ys (Payout.own b.r) j=Portions.due b.r j := by
    have u := g.payment ys p j v
    have c : taken b.r ys (Payout.own b.r) j + taken b.r ys (foreignPart b.r) j +
        (Portions.due b.r j-value allIn (groupRows b.r ys j))=Portions.due b.r j :=
      conservation ..
    rw [u.2,Nat.sub_eq_zero_of_le u.1,Nat.add_zero] at c
    exact c
  rw [(samePayers _ _ _ _ h.solidary m a).2]
  cases t : toAll b.r.x.c with
  | false =>
    have v : k∈Payout.rights b.r := by simpa [Payout.rights,t] using i
    refine ⟨_,h.amounts k v,?_⟩
    have eq : External.pool b.r.x.c d k=atRight b.r k := by
      funext w; simp [atRight,External.pool,h.solidary]
    rw [eq]
    exact paid k v
  | true =>
    have v : b.r.holder∈Payout.rights b.r := by simp [Payout.rights,t]
    rw [(sameHolders _ _ _ _ t a ((endpoints ..).mpr ⟨h.payer,h.holder⟩)).2]
    refine ⟨_,h.amounts _ v,?_⟩
    have eq : External.pool b.r.x.c d k=atRight b.r b.r.holder := by
      funext w; simp [atRight,External.pool,h.solidary,t]
    rw [eq]
    exact paid b.r.holder v

theorem uniquePayer {b c u v} (a : award b=some u) (e : award c=some v)
    (same : c.r.x.c=b.r.x.c) (order : Within (rows b.r) (rows c.r)) :
    b.r.payer=c.r.payer := by
  have g := ((award_iff ..).mp a).1
  have h := ((award_iff ..).mp e).1
  apply Classical.byContradiction
  intro ne
  have zero (k) (m : k∈Payout.rights b.r) : Portions.due b.r k=0 := by
    have i : k∈holders b.r := by
      unfold Payout.rights at m
      split at m
      · simp at m
        exact m.symm ▸ g.fit.holder
      exact m
    have ok : about b.r.x.c b.r.payer k=true := (endpoints ..).mpr ⟨g.fit.payer,i⟩
    obtain ⟨n,t,x⟩ := covered g order _ _ ok
    obtain ⟨j,s,y⟩ := covered h (original _) b.r.payer k (by rw [same]; exact ok)
    rw [same] at s y
    obtain rfl := Option.some.inj (s.symm.trans t)
    have bound := Payout.twoPayers ne allIn j
      ((rows c.r).filter (External.pool b.r.x.c b.r.payer k))
    unfold Payout.own at x y
    rw [x,y] at bound
    rw [Option.some.inj ((g.fit.amounts _ m).symm.trans t)]
    omega
  have total := (Payout.zeroSum ..).mpr zero
  rw [g.fit.total] at total
  have f : Frame (duty b.r) := ((JointDuty.determined_iff ..).mp g.fit.solidary).1
  exact Nat.ne_of_gt (Nat.mul_pos f.2.2.2 g.fit.scale) total




structure Return where
  cut : Moment
  complete : Evidence
  receipts : List BurdenSeveral.Receipt

def returned (r : Request) (p : Person) (u : Moment) :=
  ShareBack.repaid (duty r) r.payer p r.x.asOf u r.internal

def line (r : Request) (p : Person) (u : Moment) :=
  ShareBack.contribution (duty r) r.payer p r.x.asOf u

def recorded (r : Request) (p : Person) (t : Return) :=
  let later := termsAt r t.cut
  t.complete==.yes && r.x.asOf.through t.cut &&
    (rows later).all (fun w => w.time.through r.x.asOf) &&
    (Payout.firstText later).isNone &&
    t.receipts.map BurdenSeveral.Receipt.row==r.internal &&
    t.receipts.all (fun a => a.duty==duty r && a.proof==.yes &&
      a.row.time.through a.known && a.known.through t.cut &&
      decide (a.row.uid ∉ External.ids later.x) && decide (0 < line r p t.cut a.row))

def Recorded (r : Request) (p : Person) (t : Return) :=
  t.complete=.yes ∧ r.x.asOf.through t.cut=true ∧
  (∀ w∈rows (termsAt r t.cut), w.time.through r.x.asOf=true) ∧
  (∀ d, ¬Expense.Applies (termsAt r t.cut) d) ∧
  t.receipts.map BurdenSeveral.Receipt.row=r.internal ∧
  ∀ a∈t.receipts, a.duty=duty r ∧ a.proof=.yes ∧
    a.row.time.through a.known=true ∧ a.known.through t.cut=true ∧
    a.row.uid ∉ External.ids (termsAt r t.cut).x ∧ 0 < line r p t.cut a.row

theorem recorded_iff (r p t) : recorded r p t=true ↔ Recorded r p t := by
  have no (v : Option Deed) : v.isNone=true ↔ v=none := by cases v <;> simp
  simp only [recorded,Recorded,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    decide_eq_true_eq,no,Payout.noText,and_assoc]

def account (b : Record) (p : Person) (t : Return) : Option Account :=
  if recorded b.r p t then
    ((claim b p).bind Ratio.integer).map fun n => Dogma.settle n (returned b.r p t.cut)
  else none

theorem account_iff (b p t z) : account b p t=some z ↔
    Recorded b.r p t ∧ Ordinary b ∧ p∈names b.r ∧ p≠b.r.payer ∧
    ∃ n, n*(names b.r).length=(duty b.r).face ∧ Balances n (returned b.r p t.cut) z := by
  unfold account
  split
  · rename_i yes
    rw [and_iff_right ((recorded_iff ..).mp yes),Option.map_eq_some']
    simp only [integer_iff,Dogma.settle_iff,and_assoc]
    exact ⟨fun ⟨n,a,i,k,e,d⟩ => ⟨a,i,k,n,e,d⟩,fun ⟨a,i,k,n,e,d⟩ => ⟨n,a,i,k,e,d⟩⟩
  rename_i no
  simp [←recorded_iff,no]


theorem once {b p t z} (h : account b p t=some z) {a c}
    (x : a∈t.receipts) (y : c∈t.receipts) (id : a.row.uid=c.row.uid)
    {i j} (m : 0 < ShareBack.contribution (duty b.r) i j b.r.x.asOf t.cut c.row) :
    a.row=c.row ∧ b.r.payer=i ∧ p=j := by
  obtain ⟨⟨_,_,_,_,e,u⟩,⟨g,_⟩,_⟩ := (account_iff ..).mp h
  have s := g.ordered
  rw [←e] at s
  exact ⟨Trace.unique_id s (List.mem_map.mpr ⟨a,x,rfl⟩) (List.mem_map.mpr ⟨c,y,rfl⟩) id,
    ShareBack.unique_account _ _ _ _ _ _ _ _ (u c y).2.2.2.2.2 m⟩

theorem exhausted {b p t z} (h : account b p t=some z) {n}
    (e : n*(names b.r).length=(duty b.r).face) (paid : n≤returned b.r p t.cut) :
    z.credited=n ∧ z.openAmount=0 ∧ z.extra=returned b.r p t.cut-n := by
  obtain ⟨_,_,_,_,m,a,c⟩ := (account_iff ..).mp h
  have eq : m=n := Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_succ _) (a.trans e.symm)
  subst m
  rw [←(Dogma.settle_iff ..).mpr c]
  simp [Dogma.settle,Nat.min_eq_left paid,Nat.sub_eq_zero_of_le paid]

open Dogma.Cession.Policy.Insurance.Batch (Perm)



theorem rerunAccount {b ws} (g : Fit b) (raw : Perm b.r.x.cash ws)
    (p : Within (rows b.r) (rows (relist b ws).r)) (j : Person) (t : Return) :
    claim b j=claim (relist b ws) j ∧ account b j t=account (relist b ws) j t := by
  let c := relist b ws
  let r := termsAt b.r t.cut
  let s := termsAt c.r t.cut
  have later : Perm (rows r) (rows s) :=
    (raw.filter (fun e => e.deal==(External.file r.x.c).deal && e.time.through t.cut)).filter
      (fun w => w.what.forKey==(External.file r.x.c).key)
  have ids : Perm (External.ids r.x) (External.ids s.x) :=
    (Perm.refl ((letters r.x).map (fun a : Mail.Packet => a.notice.uid))).append
      (later.map Item.uid)
  have facts : Recorded b.r j t ↔ Recorded c.r j t := by
    simp only [Recorded,show ∀ w, w∈rows (termsAt b.r t.cut) ↔ w∈rows (termsAt c.r t.cut)
      from later.mem,show ∀ i, i∈External.ids (termsAt b.r t.cut).x ↔
        i∈External.ids (termsAt c.r t.cut).x from ids.mem]
    rfl
  have test : recorded b.r j t=recorded c.r j t :=
    Bool.eq_iff_iff.mpr (by rw [recorded_iff,recorded_iff,facts])
  have eq : claim b j=claim c j := by
    simp only [claim,cash,award,rerun g p]
  exact ⟨eq,by rw [account,account,test,eq]; rfl⟩



theorem pair_iff (b : Record) (face : (duty b.r).face=12) (two : (names b.r).length=2) :
    Ordinary b ↔
      ∃ p, (claim b p).bind Ratio.integer=some 6 ∧
        (∀ j n, (claim b j).bind Ratio.integer=some n ↔ j=p ∧ n=6) ∧
        inspect b=some ⟨Payout.filled b.r,some (.ordinary ⟨⟨12,2⟩,[p],⟨12,2⟩,⟨12,2⟩⟩)⟩ ∧
        (∀ ys, Within (rows b.r) ys →
          answer b.r ys=⟨Payout.filled b.r,some (.ordinary ⟨⟨12,2⟩,[p],⟨12,2⟩,⟨12,2⟩⟩)⟩) := by
  constructor
  · intro g
    have a := (cash_iff b (Payout.shares b.r)).mpr ⟨g,rfl⟩
    have l : (othersDue b.r).length+1=2 := (oneShare a).2.1.trans two
    obtain ⟨p,e⟩ : ∃ p, othersDue b.r=[p] := by
      cases h : othersDue b.r with
      | nil => simp [h] at l
      | cons p ps =>
        cases ps with
        | nil => exact ⟨p,rfl⟩
        | cons j js => simp [h] at l
    have only (j n) : (claim b j).bind Ratio.integer=some n ↔ j=p ∧ n=6 := by
      have m : j∈names b.r ∧ j≠b.r.payer ↔ j=p := by
        have u : j∈othersDue b.r ↔ j=p := by simp [e]
        simpa [Expense.othersDue,List.mem_filter] using u
      rw [integer_iff,and_iff_right g,←and_assoc,m,face,two]
      exact and_congr Iff.rfl (by omega)
    have pay := (only p 6).mpr ⟨rfl,rfl⟩
    have r := ((recourse_iff ..).mpr ((integer_iff ..).mp pay)).1
    have form : Payout.shares b.r=⟨⟨12,2⟩,[p],⟨12,2⟩,⟨12,2⟩⟩ := by
      simp [Payout.shares,Expense.unit,Expense.together,face,two,e]
    rw [form] at r
    exact ⟨p,pay,only,r,((inspect_iff ..).mp r).2.2⟩
  rintro ⟨p,h,_⟩
  exact ((integer_iff ..).mp h).1

end Dogma.Plural.HolderCoincidence
