import Dogma.ActualRankSeries



set_option autoImplicit false
namespace Dogma.Personal.Team.Book.Account.PaymentRanks.Series
open Refund (Case denominator)

def answer (x : File) (v : Reading) (a : Pact) (i : Person) :
    Option (Rule × Promise.Result × Method × Row) :=
  (assess x).bind fun p =>
    (select v a p.1 p.2).bind fun m =>
      (portion (effective x.c a) (opening x p.1) m i).bind fun row => some (p.1,p.2,m,row)

theorem answer_iff (x v a i r z m k t d) :
    answer x v a i=some (r,z,m,k,t,d) ↔
    Accounted x r z ∧ Allowed v a r z m ∧
    Entitlement (effective x.c a) (opening x r) m i k t d := by
  simp only [answer,Option.bind_eq_some,Option.some.injEq,←assess_iff,←select_iff,←portion_iff]
  constructor
  · rintro ⟨⟨s,w⟩,h,l,g,p,u,e⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := (show s=r ∧ w=z ∧ l=m ∧ p=(k,t,d) from by
      simpa only [Prod.mk.injEq] using e)
    exact ⟨h,g,u⟩
  · rintro ⟨h,g,u⟩
    exact ⟨(r,z),h,m,g,(k,t,d),u,rfl⟩

theorem original_iff (x v a i r z m k t d) :
    query x v a i=some (r,z,m,k,t,d) ↔
    answer x v a i=some (r,z,m,k,t,d) ∧ read x.c.form=some r ∧ Sequence x.c := by
  rw [query_iff,answer_iff,←external_iff,legacy_iff,assess_iff]
  exact ⟨fun ⟨⟨p,q,u⟩,g,k⟩ => ⟨⟨p,g,k⟩,q,u⟩,fun ⟨⟨p,g,k⟩,q,u⟩ => ⟨⟨p,q,u⟩,g,k⟩⟩

theorem closed (x i k t d) :
    answer x .author .ordinary i=some (.all,⟨0,expense x.c,0⟩,.proportional,k,t,d) ↔
    Ledger x .all ∧ Stream x.c ∧ prior x.c+expense x.c=(debt x.c).units ∧
    Shares x.c i k t d := by
  rw [answer_iff,proportional_iff]
  constructor
  · rintro ⟨⟨⟨b,s,_⟩,g,_⟩,_,w⟩
    exact ⟨(ledger ((defaultFull _).mpr b.1)).mp b,s,by simpa using g,w⟩
  · rintro ⟨b,s,g,w⟩
    have f := solid_ready ((ledger b.1.2.1).mpr b) s
    exact ⟨⟨f,by simpa using g,rfl,by simp only [opening,Nat.zero_add];omega⟩,
      ⟨rfl,rfl,rfl⟩,w⟩

def snapshot (x : File) (r : Rule) : Promise.Result :=
  ⟨(debt x.c).units - (prior x.c+expense x.c),expense x.c,opening x r-expense x.c⟩

theorem computed {x r} (h : Ready x r) : assess x=some (r,snapshot x r) := by
  have lim := h.2.2
  have bal := full_balance h.1 h.2.1 (who:=[(debt x.c).debtor]) (.inr (List.mem_cons_self ..))
  apply (assess_iff ..).mpr
  simp only [Accounted,snapshot,h,true_and]
  omega




def Gate (x : File) (p : Person) : Reading → Prop
  | .author | .aboveShare => False
  | .whole => prior x.c + expense x.c = (debt x.c).units
  | .covered => expense x.c =
      min ((debt x.c).units-prior x.c) (Allocation.towards p x.c.form.parts)
  | .asPaid | .broad => True

theorem common (x p v z i k t d) :
    answer x v .ordinary i=some (.overlap p,z,.proportional,k,t,d) ↔
    Accounted x (.overlap p) z ∧ Gate x p v ∧ Shares x.c i k t d := by
  rw [answer_iff,proportional_iff]
  apply and_congr_right
  intro g
  have h := g.2.1
  have eq := g.2.2.1
  have b := g.2.2.2
  simp only [opening] at b
  change (_ ∧ Shares x.c i k t d) ↔ _
  cases v <;> simp [Allowed,Gate] <;> omega

theorem addressed {x v a i r z m k t d}
    (h : answer x v a i=some (r,z,m,k,t,d)) (pos : 0<t) :
    i ∈ x.c.form.header.members ∧ i≠x.c.payer ∧ i≠(debt x.c).debtor ∧
    k=0 ∧ 0<d := by
  obtain ⟨g,_,mem,u,_,ok,rfl,j⟩ := (answer_iff ..).mp h
  have e : (effective x.c a).payer=x.c.payer := by cases a <;> rfl
  have nm : (effective x.c a).form=x.c.form := by cases a <;> rfl
  rw [nm] at mem
  rw [e] at j
  split at j
  · omega
  · rename_i ne
    exact ⟨mem,ne,fun t => (parties g.1.1).2.2 (t ▸ mem),j.1,ok.2.1⟩

theorem sum_same (xs : List Part) (f g : Part → Nat)
    (h : ∀ z ∈ xs, f z=g z) : sum f xs=sum g xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    simp only [List.forall_mem_cons] at h
    rw [sum,sum,h.1,ih h.2]



theorem gross_total {c : Case} {base m u}
    (uniq : EventKeys.Unique (c.form.parts.map Part.who))
    (mem : c.payer ∈ c.form.parts.map Part.who)
    (q : Ratio c base m u) :
    sum (fun z => kept c u z.who) c.form.parts +
      sum (fun z => claim c u z.who) c.form.parts = expense c*u.divisor := by
  have ind (n) := indicator _ c.payer n uniq
  have rem : c.weight c.payer +
      sum (fun z => if c.payer==z.who then 0 else c.weight z.who) c.form.parts =
      denominator c := by
    have j := ind (c.weight c.payer)
    rw [if_pos mem] at j
    conv => lhs;lhs; rw [←j]
    rw [←distribute]
    apply sum_same
    intro z _
    by_cases h : c.payer=z.who <;> simp [h]
  have eq : sum (fun z => if c.payer==z.who then 0 else c.weight z.who) c.form.parts =
      other c := by unfold other;omega
  have cc (i) : claim c u i=u.perWeight*(if c.payer==i then 0 else c.weight i) := by
    unfold claim
    split <;> simp
  simp only [kept,ind,if_pos mem,cc,timesSum,eq]
  rw [eq] at rem
  rw [←pool_iff] at q
  subst u
  cases m with
  | proportional => simp only [pool,←Nat.mul_add,rem]
  | retain => simp [pool]
  | excess =>
    have e : min (expense c*denominator c) (base*c.weight c.payer) +
        (expense c*denominator c-base*c.weight c.payer)=expense c*denominator c := by omega
    simp only [pool,←Nat.add_mul,e,Nat.mul_assoc]

def outstanding (c : Case) (u : Pool) :=
  sum (fun z => unpaid c u z.who) c.form.parts

theorem reconcile_pool {c : Case} {m u}
    (names : c.form.parts.map Part.who=c.form.header.members)
    (uniq : EventKeys.Unique (c.form.parts.map Part.who))
    (ok : Valid c m u)
    (tot : u.own + sum (fun z => claim c u z.who) c.form.parts = expense c*u.divisor) :
    u.own + outstanding c u + received c*u.divisor = expense c*u.divisor := by
  have loc (e) (p : e ∈ receipts c.returns c.cut) :
      e.what.part ∈ c.form.parts.map Part.who := by
    obtain ⟨_,_,_,_,_,_,g,w,_⟩ := ((Refund.movement _).mp ok.1).2.2.2 e p
    rw [names,←g]
    exact w
  have back : received c*u.divisor = sum (fun z => returned c u z.who) c.form.parts := by
    rw [Nat.mul_comm,received,←allPaid _ _ uniq loc,←timesSum]
    simp only [returned,paid,Nat.mul_comm u.divisor]
  rw [←tot,Nat.add_assoc,back,outstanding,←distribute]
  apply congrArg (Nat.add _)
  apply sum_same
  intro z j
  have m' : z.who ∈ c.form.header.members := by rw [←names];exact List.mem_map.mpr ⟨z,j,rfl⟩
  exact Nat.sub_add_cancel (ok.2.2 _ m').2

theorem net_total {c : Case} {base m u}
    (names : c.form.parts.map Part.who=c.form.header.members)
    (uniq : EventKeys.Unique (c.form.parts.map Part.who))
    (mem : c.payer ∈ c.form.header.members)
    (q : Ratio c base m u) (ok : Valid c m u) :
    u.own + outstanding c u + received c*u.divisor = expense c*u.divisor := by
  have present : c.payer ∈ c.form.parts.map Part.who := names.symm ▸ mem
  have tot := gross_total uniq present q
  simp only [kept,indicator _ _ _ uniq,if_pos present] at tot
  exact reconcile_pool names uniq ok tot



theorem conservation {x v a i r z m k t d}
    (h : answer x v a i=some (r,z,m,k,t,d)) :
    let c := effective x.c a
    let u := pool c (opening x r) m
    0<d ∧ d=u.divisor ∧
    u.own + outstanding c u + received x.c*d = expense x.c*d ∧
    (z.creditor+prior x.c)*d + u.own + outstanding c u + received x.c*d =
      (debt x.c).units*d := by
  obtain ⟨g,_,_,u,q,ok,rfl,_⟩ := (answer_iff ..).mp h
  have e := (pool_iff ..).mpr q
  have p := parties g.1.1
  have n : (effective x.c a).form=x.c.form := by cases a <;> rfl
  have w : (effective x.c a).payer=x.c.payer := by cases a <;> rfl
  have j : received (effective x.c a) = received x.c := by cases a <;> rfl
  have b : expense (effective x.c a) = expense x.c := by cases a <;> rfl
  have tot := net_total (by rw [n];exact p.1) (by rw [n];exact p.2.1)
    (by rw [n,w];exact g.1.2.1.1) q ok
  rw [j,b] at tot
  have cash := g.2.1
  rw [g.2.2.1] at cash
  simp only [e]
  refine ⟨ok.2.1,True.intro,tot,?_⟩
  rw [←cash,Nat.add_mul (z.creditor+prior x.c)]
  omega



def Recut (giver : Person) (xs ys : List Line) :=
  ∃ before after old fresh : List Line,
    xs=before ++ old ++ after ∧ ys=before ++ fresh ++ after ∧
    (∀ e ∈ old, e.what.delivery.giver=giver) ∧
    (∀ e ∈ fresh, e.what.delivery.giver=giver) ∧
    total (fun _ => true) old=total (fun _ => true) fresh

theorem total_append (f : Line → Bool) (xs ys : List Line) :
    total f (xs++ys)=total f xs+total f ys := by
  induction xs <;> simp [total, *,Nat.add_assoc]

theorem by_giver {g xs ys} (h : Recut g xs ys) (p : Person) :
    total (fun e => e.what.delivery.giver==p) xs =
    total (fun e => e.what.delivery.giver==p) ys := by
  obtain ⟨b,a,s,t,rfl,rfl,h1,h2,amt⟩ := h
  have chunk (ls : List Line) (hg : ∀ e ∈ ls, e.what.delivery.giver=g) :
      total (fun e => e.what.delivery.giver==p) ls =
        if g=p then total (fun _ => true) ls else 0 := by
    induction ls with
    | nil => simp [total]
    | cons e es ih =>
      simp only [List.forall_mem_cons] at hg
      by_cases q : g=p <;> simp [total,hg.1,ih hg.2,q]
  rw [total_append,total_append,total_append _ (b++t),total_append _ b t,
    chunk s h1,chunk t h2,amt]



structure Same (x y : File) : Prop where
  form : x.c.form=y.c.form
  payer : x.c.payer=y.c.payer
  weight : x.c.weight=y.c.weight
  cut : x.c.cut=y.c.cut
  returns : x.c.returns=y.c.returns
  checked : Refund.separate x.c=Refund.separate y.c

theorem pools {x y} (s : Same x y) (a : Pact) (m : Method)
    (amt : expense x.c=expense y.c) {b c : Nat} (op : b=c) :
    pool (effective x.c a) b m=pool (effective y.c a) c m := by
  have eq : expense (effective x.c a) = expense (effective y.c a) := by cases a <;> exact amt
  have w : (effective x.c a).weight=(effective y.c a).weight := by
    cases a <;> first | rfl | exact s.weight
  have f : (effective x.c a).form=(effective y.c a).form := by cases a <;> exact s.form
  have p : (effective x.c a).payer=(effective y.c a).payer := by cases a <;> exact s.payer
  cases m <;> simp only [pool,other,denominator,eq,w,f,p,op]

theorem stable {x y r} (s : Same x y) (hx : Ready x r) (hy : Ready y r)
    (pre : prior x.c=prior y.c) (amt : expense x.c=expense y.c)
    (parts : r=.each → opening x .each=opening y .each) :
    assess x=assess y ∧ ∀ v a i, answer x v a i=answer y v a i := by
  have debtEq : debt x.c=debt y.c := by rw [debt,debt,s.form]
  have op : opening x r=opening y r := by
    cases r with
    | each => exact parts rfl
    | _ => simp only [opening,debtEq,s.form,pre]
  have ex : assess x=assess y := by
    rw [computed hx,computed hy]
    simp only [snapshot,debtEq,pre,amt,op]
  refine ⟨ex,?_⟩
  intro v a i
  have same (m) : portion (effective x.c a) (opening x r) m i =
      portion (effective y.c a) (opening y r) m i := by
    have sep : Refund.separate (effective x.c a) = Refund.separate (effective y.c a) := by
      cases a <;> exact s.checked
    have f : (effective x.c a).form=(effective y.c a).form := by cases a <;> exact s.form
    have p : (effective x.c a).payer=(effective y.c a).payer := by cases a <;> exact s.payer
    have w : (effective x.c a).weight=(effective y.c a).weight := by
      cases a <;> first | rfl | exact s.weight
    have t : (effective x.c a).cut=(effective y.c a).cut := by cases a <;> exact s.cut
    have ret : (effective x.c a).returns=(effective y.c a).returns := by cases a <;> exact s.returns
    simp only [portion,pools s a m amt op,valid,kept,unpaid,returned,claim,sep,f,p,w,t,ret]
  simp only [answer,ex,computed hy,Option.bind,same]




theorem split_invariant {x y r} (s : Same x y) (hx : Ready x r) (hy : Ready y r)
    (joint : r≠.each)
    (h : Recut x.c.payer (events x.c) (events y.c)) :
    assess x=assess y ∧ ∀ v a i, answer x v a i=answer y v a i := by
  apply stable s hx hy _ _ (fun eq => (joint eq).elim)
  · unfold prior debt
    rw [s.form]
    exact by_giver h _
  · unfold expense
    rw [s.payer]
    exact by_giver h _





namespace Agreement

def shared (x : File) (p : Person) :=
  Allocation.paidOn x.sheet p ((events x.c).filter fun e => e.what.delivery.giver==x.c.payer)

def blend (c : Case) (j : Nat) : Pool :=
  ⟨denominator c,(expense c-j)*denominator c+j*c.weight c.payer,j⟩

def allocate (x : File) (p i : Person) : Option Row :=
  let u := blend x.c (shared x p)
  if assess x = some (.all,⟨0,expense x.c,0⟩) ∧
    p ∈ x.c.form.header.members ∧ shared x p ≤ expense x.c ∧ i ∈ x.c.form.header.members ∧
    valid x.c .proportional u=true then some (kept x.c u i,unpaid x.c u i,u.divisor)
  else none

def Split (x : File) (p i : Person) (k t d : Nat) :=
  Ledger x .all ∧ Stream x.c ∧ prior x.c+expense x.c=(debt x.c).units ∧
  p ∈ x.c.form.header.members ∧ shared x p ≤ expense x.c ∧ i ∈ x.c.form.header.members ∧
  Valid x.c .proportional (blend x.c (shared x p)) ∧ d=denominator x.c ∧
  (if i=x.c.payer then
    k=(expense x.c-shared x p)*d+shared x p*x.c.weight i ∧ t=0
   else k=0 ∧ t+paid x.c.returns x.c.cut i*d=shared x p*x.c.weight i)

theorem allocate_iff (x p i k t d) :
    allocate x p i=some (k,t,d) ↔ Split x p i k t d := by
  have ext : assess x=some (.all,⟨0,expense x.c,0⟩) ↔
      Ledger x .all ∧ Stream x.c ∧ prior x.c+expense x.c=(debt x.c).units := by
    rw [assess_iff]
    constructor
    · rintro ⟨⟨b,s,_⟩,h,_⟩
      exact ⟨(ledger ((defaultFull _).mpr b.1)).mp b,s,by simpa using h⟩
    · rintro ⟨b,s,h⟩
      exact ⟨solid_ready ((ledger b.1.2.1).mpr b) s,by simpa using h,rfl,
        by simp only [opening,Nat.zero_add];omega⟩
  simp only [allocate,Split]
  split
  · rename_i good
    simp only [ext,valid_iff] at good
    obtain ⟨⟨b,s,f⟩,pm,cap,im,ok⟩ := good
    have limit := (ok.2.2 i im).2
    simp only [b,s,f,pm,cap,im,ok,true_and]
    simp only [Option.some.injEq,Prod.mk.injEq,kept,
      unpaid,claim,returned,blend,beq_iff_eq] at limit ⊢
    by_cases g : i=x.c.payer
    · simp [g,eq_comm,and_left_comm,and_assoc,and_comm]
      intro _ hd
      rw [hd]
    · simp only [g,Ne.symm g,if_false] at limit ⊢
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,by omega⟩
      · rintro ⟨rfl,rfl,y⟩
        exact ⟨rfl,by omega,rfl⟩
  · rename_i bad
    simp only [ext,valid_iff] at bad
    constructor
    · intro h
      cases h
    · rintro ⟨b,s,f,g,n,im,ok,_⟩
      exact (bad ⟨⟨b,s,f⟩,g,n,im,ok⟩).elim

theorem balance {x p i k t d} (h : allocate x p i=some (k,t,d)) :
    let u := blend x.c (shared x p)
    u.own + outstanding x.c u + received x.c*d = expense x.c*d := by
  obtain ⟨b,s,_,_,cap,_,ok,rfl,_⟩ := (allocate_iff ..).mp h
  obtain ⟨eq,uniq,_⟩ := parties ((ledger b.1.2.1).mpr b)
  let c := x.c
  let j := shared x p
  apply reconcile_pool eq uniq ok
  have mem : c.payer ∈ c.form.parts.map Part.who := by rw [eq];exact s.1
  have ind := indicator _ c.payer (j*c.weight c.payer) uniq
  rw [if_pos mem] at ind
  have gross : j*c.weight c.payer + sum (fun z => claim c (blend c j) z.who) c.form.parts =
      j*denominator c := by
    rw [←ind,←distribute,denominator,←timesSum]
    apply sum_same
    intro z _
    by_cases g : c.payer=z.who <;> simp [claim,blend,g]
  change (expense c-j)*denominator c+j*c.weight c.payer + _ = expense c*denominator c
  rw [Nat.add_assoc,gross,←Nat.add_mul,Nat.sub_add_cancel cap]

theorem stable_under_split {x y} (s : Same x y) (hx : Ready x .all) (hy : Ready y .all)
    (h : Recut x.c.payer (events x.c) (events y.c)) {p} (link : shared x p=shared y p) (i) :
    allocate x p i=allocate y p i := by
  have ex := (split_invariant s hx hy (by decide) h).1
  have pay : expense x.c=expense y.c := by unfold expense;rw [s.payer];exact by_giver h _
  simp only [allocate,ex,pay,s.form,s.payer,s.weight,s.cut,s.returns,s.checked,
    link,blend,denominator,valid,kept,unpaid,claim,returned]

end Agreement
end Dogma.Personal.Team.Book.Account.PaymentRanks.Series
