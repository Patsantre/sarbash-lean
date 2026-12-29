import Dogma.PaymentRanksShares





set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks
open Refund (Case)

inductive Reading where
  | author
  | whole
  | covered
  | asPaid
  | aboveShare
  | broad
  deriving DecidableEq, Repr




inductive Pact where
  | ordinary
  | redistribute (weight : Person → Nat)
  | ownExpense
  | unspecified

def effective (c : Case) : Pact → Case
  | .redistribute w => {c with weight:=w}
  | _ => c

def select (v : Reading) (a : Pact) (r : Rule) (z : Promise.Result) : Option Method :=
  match a with
  | .unspecified => none
  | .ownExpense => some .retain
  | .redistribute _ => some .proportional
  | .ordinary =>
    match v,r with
    | .broad,_ => some .proportional
    | _,.each => none
    | .author,.all => if z.creditor=0 then some .proportional else none
    | .author,.overlap _ => none
    | .whole,_ => if z.creditor=0 then some .proportional else none
    | .covered,_ => if z.freeLimit=0 then some .proportional else none
    | .asPaid,_ => some .proportional
    | .aboveShare,_ => some .excess

def Allowed (v : Reading) (a : Pact) (r : Rule) (z : Promise.Result) (m : Method) : Prop :=
  match a with
  | .unspecified => False
  | .ownExpense => m=.retain
  | .redistribute _ => m=.proportional
  | .ordinary =>
    match v with
    | .author => r=.all ∧ z.creditor=0 ∧ m=.proportional
    | .whole => r≠.each ∧ z.creditor=0 ∧ m=.proportional
    | .covered => r≠.each ∧ z.freeLimit=0 ∧ m=.proportional
    | .asPaid => r≠.each ∧ m=.proportional
    | .aboveShare => r≠.each ∧ m=.excess
    | .broad => m=.proportional

theorem select_iff (v a r z m) : select v a r z=some m ↔ Allowed v a r z m := by
  cases a with
  | ordinary =>
    cases v <;> cases r <;> simp [select,Allowed,eq_comm] <;> split <;> simp_all [eq_comm]
  | _ => simp [select,Allowed,eq_comm]



def review (x : File) (v : Reading) (a : Pact) :=
  (external x).bind fun p => some (p.1,p.2,select v a p.1 p.2)

theorem unresolved_iff (x v a r z) :
    review x v a=some (r,z,none) ↔ Statement x r z ∧ ¬∃ m, Allowed v a r z m := by
  simp only [review,Option.bind_eq_some,Option.some.injEq,←external_iff,←select_iff]
  constructor
  · rintro ⟨⟨s,w⟩,h,e⟩
    simp only [Prod.mk.injEq] at e
    rcases e with ⟨rfl,rfl,p⟩
    exact ⟨h,by simp [p]⟩
  · rintro ⟨h,g⟩
    refine ⟨(r,z),h,?_⟩
    cases e : select v a r z with
    | none => simp [e]
    | some m => exact (g ⟨m,e⟩).elim

def query (x : File) (v : Reading) (a : Pact) (i : Person) :
    Option (Rule × Promise.Result × Method × Row) :=
  (external x).bind fun p =>
    (select v a p.1 p.2).bind fun m =>
      (portion (effective x.c a) (opening x p.1) m i).bind fun row => some (p.1,p.2,m,row)


theorem query_iff (x v a i r z m k t d) :
    query x v a i=some (r,z,m,k,t,d) ↔
      Statement x r z ∧ Allowed v a r z m ∧
      Entitlement (effective x.c a) (opening x r) m i k t d := by
  simp only [query,Option.bind_eq_some,Option.some.injEq,←external_iff,←select_iff,←portion_iff]
  constructor
  · rintro ⟨⟨s,w⟩,h,l,g,p,u,e⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show s=r ∧ w=z ∧ l=m ∧ p=(k,t,d) from by
      simpa only [Prod.mk.injEq] using e)
    exact ⟨h,g,u⟩
  · rintro ⟨h,g,u⟩
    exact ⟨(r,z),h,m,g,(k,t,d),u,rfl⟩



def Shares (c : Case) (i k t d : Nat) :=
  i ∈ c.form.header.members ∧ Refund.separate c=true ∧
  d=Refund.denominator c ∧ 0<d ∧
  (∀ j ∈ c.form.header.members, 0<c.weight j ∧
    paid c.returns c.cut j*d ≤ (if j=c.payer then 0 else expense c*c.weight j)) ∧
  (if i=c.payer then k=expense c*c.weight i ∧ t=0
   else k=0 ∧ t+paid c.returns c.cut i*d=expense c*c.weight i)

theorem proportional_iff (c b i k t d) :
    Entitlement c b .proportional i k t d ↔ Shares c i k t d := by
  have different : Method.proportional ≠ Method.retain := by decide
  simp only [Entitlement,←pool_iff,exists_eq_left',Valid,pool,returned,claim,
    beq_iff_eq,eq_comm (a:=c.payer),different,false_or,Shares]
  constructor
  · rintro ⟨i0,⟨s,N,g⟩,rfl,j⟩
    refine ⟨i0,s,rfl,N,g,?_⟩
    split at j
    · rename_i e; simp_all
    · simp [*]
  · rintro ⟨i0,s,rfl,N,g,j⟩
    refine ⟨i0,⟨s,N,g⟩,rfl,?_⟩
    split at j
    · rename_i e; simp_all
    · simp [*]

theorem solid {x} (g : Ledger x .all) (s : Sequence x.c) :
    Facts x .all ∧ left x .all [x.c.payer] + prior x.c + expense x.c=(debt x.c).units := by
  have a : ask x [x.c.payer]=some (left x .all [x.c.payer]) :=
    (creditor_iff g ..).mpr ⟨by simp,by simp [s.1],rfl⟩
  have e := Allocation.fully a (.inl g.1.2.1)
  change left x .all [x.c.payer] + total (fun _ => true) (events x.c)=(debt x.c).units at e
  rw [(cash g s).1] at e
  exact ⟨⟨g,s,by simp only [opening]; omega⟩,by omega⟩




theorem closed_iff (x i k t d) :
    query x .author .ordinary i =
      some (.all,⟨0,expense x.c,0⟩,.proportional,k,t,d) ↔
    Ledger x .all ∧ Sequence x.c ∧ prior x.c+expense x.c=(debt x.c).units ∧
    Shares x.c i k t d := by
  rw [query_iff,proportional_iff]
  constructor
  · rintro ⟨⟨g,h,_,_⟩,_,w⟩
    exact ⟨g.1,g.2.1,by simpa using h,w⟩
  · rintro ⟨g,s,b,w⟩
    obtain ⟨f,k0⟩ := solid g s
    refine ⟨⟨f,by simpa using b,rfl,?_⟩,⟨rfl,rfl,rfl⟩,w⟩
    change 0=left x .all [x.c.payer]
    omega



theorem common_iff (x slot z i k t d) :
    query x .covered .ordinary i =
      some (.overlap slot,z,.proportional,k,t,d) ↔
    Statement x (.overlap slot) z ∧
    expense x.c=min ((debt x.c).units-prior x.c) (Allocation.towards slot x.c.form.parts) ∧
    Shares x.c i k t d := by
  rw [query_iff,proportional_iff]
  change (_ ∧ ((Rule.overlap slot)≠.each ∧ z.freeLimit=0 ∧
    Method.proportional=.proportional) ∧ Shares x.c i k t d) ↔ _
  constructor
  · rintro ⟨g,⟨_,u,_⟩,w⟩
    have eq := g.1.2.2
    simp only [opening] at eq
    have same := g.2.2.2
    exact ⟨g,by omega,w⟩
  · rintro ⟨g,u,w⟩
    have eq := g.1.2.2
    simp only [opening] at eq
    have same := g.2.2.2
    exact ⟨g,⟨by simp,by omega,rfl⟩,w⟩

def adjusted (x : File) (a : Pact) := {x with c:=effective x.c a}

theorem unchanged (x a) : external (adjusted x a)=external x := by cases a <;> rfl



theorem positive {x v a i r z m k t d}
    (h : query x v a i=some (r,z,m,k,t,d)) (pos : 0<t) :
    i ∈ x.c.form.header.members ∧ i≠x.c.payer ∧ i≠(debt x.c).debtor ∧ k=0 ∧
    0<d ∧ (m=.excess → opening x r*(effective x.c a).weight x.c.payer <
      expense x.c*Refund.denominator (effective x.c a)) := by
  obtain ⟨g,_,mem,u,b,ok,rfl,j⟩ := (query_iff ..).mp h
  have e : (effective x.c a).payer=x.c.payer := by cases a <;> rfl
  have nm : (effective x.c a).form=x.c.form := by cases a <;> rfl
  rw [nm] at mem
  have ne : i≠(debt x.c).debtor := by
    have un := ((united_iff ..).mp g.1.1.1.1).2.2.2.1.2.1
    cases un with
    | add fresh _ =>
      intro eq
      rw [eq] at mem
      exact fresh (List.mem_cons_of_mem _ mem)
  rw [e] at j
  split at j
  · omega
  · rename_i diff
    refine ⟨mem,diff,ne,j.1,ok.2.1,?_⟩
    intro ex
    subst m
    rw [←pool_iff] at b
    subst u
    have step : 0<(pool (effective x.c a) (opening x r) .excess).perWeight := by
      apply Nat.pos_of_ne_zero
      intro le
      rw [le,Nat.zero_mul] at j
      exact (Nat.ne_of_gt (Nat.add_pos_left pos _)) j.2
    have lt := (excess_iff ..).mp step
    rw [e] at lt
    have same : expense (effective x.c a)=expense x.c := by cases a <;> rfl
    rwa [same] at lt




def budget (c : Case) (u : Pool) (fromDebtor fromOthers : Nat) :=
  decide (fromOthers*u.divisor ≤ sum (fun z => unpaid c u z.who) c.form.parts ∧
    fromDebtor + fromOthers ≤ expense c - received c)

theorem budget_iff {x r z b m u} (h : Statement x r z) (p : Ratio x.c b m u)
    (ok : Valid x.c m u) (n q) :
    budget x.c u n q=true ↔
    q*u.divisor ≤ sum (fun y => unpaid x.c u y.who) x.c.form.parts ∧
    n+q+received x.c ≤ z.successor := by
  have w := combined h.1 p ok
  have bound : received x.c≤expense x.c := by
    by_cases g : received x.c ≤ expense x.c
    · exact g
    · have j := Nat.mul_lt_mul_of_pos_right (Nat.lt_of_not_ge g) ok.2.1
      omega
  simp only [budget,decide_eq_true_eq,h.2.2.1]
  omega




def fits (x : File) (v : Reading) (a : Pact) (n q : Nat) : Bool :=
  match review x v a with
  | some (r,_,some m) =>
    let c := effective x.c a
    let u := pool c (opening x r) m
    valid c m u && budget c u n q
  | _ => false

theorem fits_iff (x v a n q) : fits x v a n q=true ↔
    ∃ r z m u, Statement x r z ∧ Allowed v a r z m ∧
      Ratio (effective x.c a) (opening x r) m u ∧ Valid (effective x.c a) m u ∧
      q*u.divisor ≤ sum (fun y => unpaid (effective x.c a) u y.who) x.c.form.parts ∧
      n+q+received x.c ≤ z.successor := by
  have form : (effective x.c a).form=x.c.form := by cases a <;> rfl
  have back : received (effective x.c a)=received x.c := by cases a <;> rfl
  simp only [fits,review,Option.bind]
  constructor
  · cases e : external x with
    | none => simp
    | some p =>
      obtain ⟨r,z⟩ := p
      cases k : select v a r z with
      | none => simp [k]
      | some m =>
        simp only [k,Bool.and_eq_true,valid_iff]
        rintro ⟨h,b⟩
        have g := (external_iff ..).mp e
        have ga : Statement (adjusted x a) r z :=
          (external_iff ..).mp (by rw [unchanged];exact e)
        have f := (pool_iff (effective x.c a) (opening x r) m _).mp rfl
        refine ⟨r,z,m,_,g,(select_iff ..).mp k,f,h,?_⟩
        rw [←form,←back]
        exact (budget_iff ga f h n q).mp b
  · rintro ⟨r,z,m,u,g,k,f,h,j⟩
    have e := (external_iff ..).mpr g
    have ga : Statement (adjusted x a) r z :=
      (external_iff ..).mp (by rw [unchanged];exact e)
    simp only [e,(select_iff ..).mpr k,(pool_iff ..).mpr f,Bool.and_eq_true,valid_iff]
    rw [←form,←back] at j
    exact ⟨h,(budget_iff ga f h n q).mpr j⟩


def posting (x : File) := Refund.Posting.allocated x.force x.sheet

theorem prior_zero {x r} (h : Facts x r) :
    prior x.c=0 ↔ ∀ e ∈ events x.c, e.what.delivery.giver≠(debt x.c).debtor := by
  have pos : ∀ e ∈ events x.c, 0<e.what.delivery.units := by
    intro e he
    obtain ⟨p,yes⟩ := List.mem_filter.mp he
    obtain ⟨mem,t⟩ := List.mem_filter.mp p
    exact (h.1.2.2.1.2.2.2.2 e mem t yes).2.2.2.2.2.1
  change total (fun e => e.what.delivery.giver==(debt x.c).debtor) (events x.c)=0 ↔ _
  revert pos
  induction events x.c with
  | nil => simp [total]
  | cons y ys ih =>
    intro pos
    simp only [List.forall_mem_cons] at pos ⊢
    by_cases g : y.what.delivery.giver=(debt x.c).debtor
    · simp [total,g]; omega
    · simp [total,g,ih pos.2]

theorem old_iff {x r z} (ok : external x=some (r,z)) :
    Refund.funded x.c (posting x)=true ↔ r=.all ∧ z.creditor=0 ∧ prior x.c=0 := by
  obtain ⟨f,_,_,_⟩ := (external_iff ..).mp ok
  have credit : Refund.credit x.c (posting x)=some z.freeLimit := (transfers ok).2.2.2.1
  have whole (e : r=.all) : z.freeLimit=z.creditor := by
    subst r
    have h := (transfers ok).2.2.2.1
    have t := Allocation.fully h (.inl f.1.1.2.1)
    have v := (cash f.1 f.2.1).1
    change z.freeLimit + total (fun _ => true) (events x.c)=(debt x.c).units at t
    rw [v] at t
    have p := (external_iff ..).mp ok
    have k := p.2.1
    rw [p.2.2.1] at k
    omega
  rw [Refund.funds_iff,credit,prior_zero f]
  constructor
  · rintro ⟨g,_,_,t,a⟩
    have e := Option.some.inj (f.1.1.2.1.symm.trans g)
    refine ⟨e,(whole e).symm.trans (Option.some.inj t),?_⟩
    intro y k
    rw [(a _ k).2]
    exact Ne.symm (distinct f.1 f.2.1)
  · rintro ⟨e,k,n⟩
    refine ⟨f.1.1.2.1.trans (congrArg some e),f.2.1.1,f.2.1.2.1,
      congrArg some ((whole e).trans k),?_⟩
    intro y mem
    rcases f.2.1.2.2.2 y mem with d | ⟨g,t⟩
    · exact (n _ mem d.1).elim
    · exact ⟨by simp [t,Moment.through],g⟩

theorem same_portion {x r z} (ok : external x=some (r,z))
    (old : Refund.funded x.c (posting x)=true) (i) :
    portion x.c (opening x r) .proportional i=Refund.portion x.c (posting x) i := by
  obtain ⟨_,n,p⟩ := (old_iff ok).mp old
  have e : expense x.c=x.c.form.header.debt.units :=
    ((external_iff ..).mp ok).2.2.1.symm.trans (((transfers ok).2.2.1).mpr ⟨p,n⟩)
  let u := pool x.c (opening x r) .proportional
  have validEq : valid x.c .proportional u=Refund.approved x.c (posting x) := by
    apply Bool.eq_iff_iff.mpr
    simp only [valid_iff,Refund.approved_iff,Valid,Refund.Balanced,old,true_and,
      u,pool,e,returned,claim,Refund.spent,Refund.gross]
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply forall_congr';intro j
    apply forall_congr';intro _
    by_cases g : j=x.c.payer
    · have different : Method.proportional ≠ Method.retain := by decide
      simp only [g,beq_self_eq_true,if_true,different,false_or,true_implies,Nat.le_zero]
      constructor
      · rintro ⟨a,j⟩; exact ⟨a,by rw [j]; exact Nat.zero_le _,j⟩
      · exact fun j => ⟨j.1,j.2.2⟩
    · simp [g,Ne.symm g]
  unfold portion Refund.portion
  dsimp only
  rw [validEq]
  split
  · by_cases j : i=x.c.payer
    · simp [j,kept,unpaid,claim,pool,e,Refund.kept,Refund.rest,Refund.gross]
    · simp [kept,unpaid,claim,returned,pool,e,Refund.kept,Refund.rest,Refund.gross,
        Refund.spent,j,Ne.symm j]
  · rfl

end Dogma.Personal.Team.Book.Account.PaymentRanks
