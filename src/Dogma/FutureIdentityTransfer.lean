import Dogma.FutureIdentity


set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Cession.Prospect.Individual
open Named Named.General Named.General.Sums

def check (b : Boundary) (m : Method) (w : Clause) (j : Book) (x : Sale) (t : Moment) :=
  j.complete && timing b w x && w.date.through t && w.date == compared w x t &&
    w.terms.seller == w.wording.seller && Many.distinct ((stock j.claims t).map pair) &&
    posted w j t && identifies b m w j x

def Frame (b : Boundary) (w : Clause) (j : Book) (x : Sale) (t : Moment) :=
  j.complete = true ∧ timing b w x = true ∧ w.date.through t = true ∧
    w.date = compared w x t ∧ w.terms.seller = w.wording.seller ∧
    Many.Distinct ((stock j.claims t).map pair) ∧ Posted w j t

def Identified (b : Boundary) (m : Method) (w : Clause) (j : Book) (x : Sale) (t : Moment) :=
  Frame b w j x t ∧ Warrant m w ∧ Only b w (earlierCash w j) x ∧ Only b w j x

theorem check_iff (b m w j x t) : check b m w j x t = true ↔ Identified b m w j x t := by
  simp only [check,Identified,Frame,Bool.and_eq_true,beq_iff_eq,Many.distinct_iff,posted_iff,and_assoc]
  repeat' apply and_congr_right; intro
  all_goals first | assumption | apply identifies_iff; exact smaller _ _ _ _ (by assumption) (by assumption)

def assign (b : Boundary) (m : Method) (w : Clause) (j : Book) (x : Sale)
    (cut seen : Moment) (ok : Bool) (n : Nat) : Option Outcome := do
  let t ← whenAt w.terms x x.born
  if check b m w j x t then execute w j x t cut seen ok .money n else none

theorem checked (b m w j x cut seen ok n u) :
    assign b m w j x cut seen ok n = some u ↔
      whenAt w.terms x x.born = some u.acquired.date ∧
      Identified b m w j x u.acquired.date ∧
      execute w j x u.acquired.date cut seen ok .money n = some u := by
  simp only [assign,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨t,e,h⟩
    split at h
    · rename_i k
      have d := (origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ h).1
      cases Option.some.inj (e.symm.trans d)
      exact ⟨d,(check_iff ..).mp k,h⟩
    contradiction
  rintro ⟨e,k,h⟩
  exact ⟨_,e,by rw [if_pos ((check_iff ..).mpr k)]; exact h⟩

theorem oldCheck (w j x t s) (one : w.choice = .one) :
    check .strict .described w j x t = true ↔ Found w j x t s := by
  rw [check_iff]
  have time : timing .strict w x = compatible w x := by
    unfold timing
    cases w.stage <;> rfl
  constructor
  · rintro ⟨⟨a,c,d,e,l,h,p⟩,⟨_,nonempty⟩,i,r⟩
    have ids := smaller j w .strict t d h
    have mem : x ∈ domain .strict w j :=
      (List.mem_filter.mp (List.mem_filter.mp ((eligible_iff ..).mpr r.1)).1).1
    refine ⟨a,time ▸ c,d,e,l,by rw [← strictDomain]; exact mem,by rw [← strictDomain];exact ids,
      h,⟨p,?_⟩,?_⟩
    · exact (strict_iff _ (earlierCash w j) _ _ one ids mem).mpr ⟨nonempty,(only_iff _ _ (earlierCash w j) _ ids).mpr i⟩
    exact (strict_iff _ _ _ _ one ids mem).mpr ⟨nonempty,(only_iff _ _ _ _ ids).mpr r⟩
  rintro ⟨a,c,d,e,l,mem,ids,h,⟨p,i⟩,r⟩
  rw [← strictDomain] at mem ids
  obtain ⟨k,q⟩ := (strict_iff _ _ _ _ one ids mem).mp r
  exact ⟨⟨a,time.symm ▸ c,d,e,l,h,p⟩,⟨one,k⟩,
    (only_iff _ _ (earlierCash w j) _ ids).mp ((strict_iff _ (earlierCash w j) _ _ one ids mem).mp i).2,
    (only_iff _ _ _ _ ids).mp q⟩

theorem legacy (w j x cut seen ok n) (one : w.choice = .one) :
    assign .strict .described w j x cut seen ok n = run w j x cut seen ok .money n := by
  have eq (t) : check .strict .described w j x t = find w j x t seen := by
    rw [Bool.eq_iff_iff,oldCheck _ _ _ _ seen one,find_iff]
  simp only [assign,run,eq]

private theorem localKeys (xs : List Sale) (x : Sale)
    (h : Many.Distinct (xs.map pair)) (a : ∀ y ∈ xs, y.right.b.deal = x.right.b.deal) :
    Many.Distinct (xs.map ref) := by
  induction xs with
  | nil => exact .nil
  | cons y ys ih =>
    cases h with | cons k q =>
      refine .cons (fun m => ?_) (ih q (fun z i => a z (.tail _ i)))
      obtain ⟨z,i,u⟩ := List.mem_map.mp m
      exact k (List.mem_map.mpr ⟨z,i,Prod.ext ((a z (.tail _ i)).trans (a y (.head _)).symm) u⟩)

private theorem each (a : Agreement) (xs : List Sale) (x : Sale) (t s : Moment)
    (ids : Many.Distinct (xs.map pair)) (i : x ∈ xs) (w : Within {seller:=a.seller} x) :
    Selected {seller:=a.seller} (sphere x xs .each) x .each t s := by
  refine ⟨by simp,?_,List.mem_filter.mpr ⟨i,by simp⟩,w,.inl rfl⟩
  apply localKeys _ x (filterKeys (filterKeys ids _) _)
  intro y m
  exact (beq_iff_eq ..).mp (List.mem_filter.mp (List.mem_filter.mp m).1).2



def Passage (w : Clause) (j : Book) (x : Sale) (t cut seen : Moment) (ok : Bool)
    (n : Nat) (u : Outcome) :=
  cut.through seen = true ∧
  (∀ p ∈ j.cash, (p.deal,p.what.forKey) = pair x → p.time ≠ t) ∧
  Fits x (basis j x t) n .money ∧
  Change (Live.remaining x (basis j x t)).right (Live.convey w.terms x t n) cut ok u.part ∧
  u.atStart = ⟨w.terms.seller,x.born⟩ ∧ u.acquired = ⟨w.terms.buyer,t⟩

private theorem stockAgain (xs : List Sale) (a t : Moment) (l : a.through t = true) :
    stock (stock xs a) t = stock xs a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have le : x.born.through a = true → x.born.through t = true := by
      simp only [Moment.through_iff] at l ⊢
      omega
    unfold stock at *
    cases k : x.born.through a
    · simp [List.filter_cons,k,ih]
    simp [List.filter_cons,k,le k,ih]

theorem execution_iff (b w j x t cut seen ok n u)
    (dt : whenAt w.terms x x.born = some t) (h : Frame b w j x t)
    (mem : x ∈ stock j.claims w.date) :
    execute w j x t cut seen ok .money n = some u ↔ Passage w j x t cut seen ok n u := by
  constructor
  · intro exec
    obtain ⟨d,_,_,cs,_,_,_,atS,toB⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ exec
    have et := Option.some.inj (d.symm.trans dt)
    obtain ⟨_,v,z,_,acc,c,_,acq⟩ := (transmitted ..).mp exec
    rw [← acq,et] at acc c
    obtain ⟨rec,fmt,bal⟩ := (recognized ..).mp acc
    have eq : basis j x t = z := (balance_iff ..).mpr bal
    refine ⟨cs,?_,fmt,by rw [eq];exact c,atS,by rw [← toB,← et]⟩
    intro p i k e
    exact (rec.2.2.2.2.2.2 p ((related ..).mpr ⟨i,by simp [e,Moment.through],k⟩)).2.1 e
  rintro ⟨cs,free,fmt,c,start,acq⟩
  obtain ⟨complete,order,le,point,_,ids,pay⟩ := h
  have known : x ∈ stock j.claims t := by
    obtain ⟨i,l⟩ := (stock_iff ..).mp mem
    exact (stock_iff ..).mpr ⟨i,by simp only [Moment.through_iff] at l le ⊢;omega⟩
  have ⟨_,tc,matchR,pos,ord,_,_,permit,_⟩ := c
  have posX : 0 < x.right.b.units := by
    change 0 < (basis j x t).openAmount at pos
    simp only [amountAt,balance,settle] at pos
    omega
  have own : Within {seller:=w.terms.seller} x := by
    obtain ⟨_,_,_,cred,_,_,ne⟩ := matchR
    change x.right.b.creditor = w.terms.seller at cred
    change w.terms.seller ≠ x.right.b.debtor at ne
    simp [Within,cred,ne,posX]
  have through : t.through seen = true := by
    change t.through cut = true at tc
    simp only [Moment.through_iff] at tc cs ⊢
    omega
  have recordedP : Recorded w.terms x t seen (wires j x t) := by
    refine ⟨dt,through,matchR.2.2.2.2.1,Ne.symm matchR.2.2.2.2.2.1,own,
      Trace.ordered_subset pay.1 _,?_⟩
    intro p i
    obtain ⟨a,d,g⟩ := (related ..).mp i
    obtain ⟨different,prior,good⟩ := realWire _ _ _ pay ids _ known _ i
    exact ⟨different,free p a g,by simp only [Moment.through_iff] at d through ⊢;omega,
      fun _ => ⟨prior,good⟩⟩
  let v : Outcome := ⟨⟨w.terms.seller,x.born⟩,⟨w.terms.buyer,t⟩,
    splitAt x.right (move w.terms x t) x.right.b.units⟩
  have full : Change x.right (shift w.terms x t) cut ok v.part := by
    refine ⟨⟨t,rfl,by simp [shift,move,Moment.through],tc⟩,tc,matchR,posX,ord,⟨rfl,rfl,rfl,rfl⟩,?_,permit,?_⟩
    · simpa [shift,count] using posX
    simp only [shift,count,Nat.min_self,← split_iff]
  have oldIds := earlierIds j w t le ids
  apply (transmitted ..).mpr
  refine ⟨?_,v,basis j x t,?_,(recognized ..).mpr ⟨recordedP,fmt,(balance_iff ..).mp rfl⟩,c,start,acq⟩
  · unfold rule
    split
    · rename_i atBirth
      have first : w.terms.agreed.earlier x.born = true := by
        cases b <;> simpa [timing,compatible,atBirth] using order
      have same : w.date = x.born := by simpa [compared,atBirth] using point
      exact ⟨same,by simp [same,Moment.through,first],⟨_,dt,ids⟩,each _ _ _ _ _ oldIds mem own⟩
    trivial
  have enough : Many.Distinct ((stock (list j.claims (rule w)) t).map pair) ∧
      x ∈ stock (list j.claims (rule w)) t := by
    unfold rule
    split
    · rw [list,stockAgain _ _ _ le]
      exact ⟨oldIds,mem⟩
    exact ⟨ids,known⟩
  refine (current_iff ..).mpr ⟨t,dt,enough.1,(snapshot_iff ..).mpr
    ⟨t,dt,complete,cs,rfl,?_,full,rfl,rfl⟩⟩
  rw [commute]
  exact each _ _ _ _ _ enough.1 enough.2 own

theorem assign_iff (b m w j x cut seen ok n u) :
    assign b m w j x cut seen ok n = some u ↔
      whenAt w.terms x x.born = some u.acquired.date ∧
      Identified b m w j x u.acquired.date ∧ Passage w j x u.acquired.date cut seen ok n u := by
  rw [checked]
  apply and_congr_right
  intro d
  apply and_congr_right
  intro k
  have q := k.2.2.2.1
  exact execution_iff _ _ _ _ _ _ _ _ _ _ d k.1 ((stock_iff ..).mpr ⟨q.1,q.2.1⟩)

theorem onDate (b m w j x cut seen ok n u t) (atTime : whenAt w.terms x x.born = some t) :
    assign b m w j x cut seen ok n = some u ↔
      check b m w j x t = true ∧ Passage w j x t cut seen ok n u := by
  simp only [assign,atTime,bind,Option.bind]
  split
  · rename_i k
    have a := (check_iff ..).mp k
    have q := a.2.2.2.1
    rw [execution_iff _ _ _ _ _ _ _ _ _ _ atTime a.1 ((stock_iff ..).mpr ⟨q.1,q.2.1⟩)]
    simp only [k,true_and]
  · rename_i k
    simp [k]

theorem sameClaim (b m w j x cut seen ok n u y c s good k v)
    (h : assign b m w j x cut seen ok n = some u)
    (g : assign b m w j y c s good k = some v) : x = y :=
  ((assign_iff ..).mp h).2.1.2.2.2.2 y ((assign_iff ..).mp g).2.1.2.2.2.1

theorem allocation (b m w j x cut seen ok n u)
    (h : assign b m w j x cut seen ok n = some u) :
    let t := u.acquired.date
    let paid := volume x.right.b t j.cash
    let due := x.right.b.units - paid
    u.atStart = ⟨w.terms.seller,x.born⟩ ∧ u.acquired.party = w.terms.buyer ∧
    x.born.through t = true ∧ w.date.through t = true ∧ t.through cut = true ∧
    u.part.acquired = {x.right with b:={x.right.b with creditor:=w.terms.buyer,units:=min due n}} ∧
    u.part.prior = {x.right with b:={x.right.b with units:=due-min due n}} ∧
    0 < u.part.acquired.b.units ∧ u.part.atDate = t ∧
    paid + u.part.prior.b.units + u.part.acquired.b.units = x.right.b.units := by
  obtain ⟨_,a,e⟩ := (checked ..).mp h
  obtain ⟨_,t,c,_,_,_,_,start,buyer⟩ := origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  obtain ⟨z,_,_,bal,r,l,k,v,_⟩ := carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
  have eq : basis j x u.acquired.date = z := (balance_iff ..).mpr bal
  rw [amountAt] at eq
  subst z
  refine ⟨start,buyer,t,a.1.2.2.1,c,r,l,k,v,?_⟩
  rw [r] at k
  rw [r,l]
  simp only [balance,settle] at k ⊢
  omega

theorem extinguished (b m w j x cut seen ok n t)
    (date : whenAt w.terms x x.born = some t)
    (paid : x.right.b.units ≤ volume x.right.b t j.cash) :
    assign b m w j x cut seen ok n = none := by
  cases e : assign b m w j x cut seen ok n with
  | none => rfl
  | some u =>
    have a := Option.some.inj (((assign_iff ..).mp e).1.symm.trans date)
    obtain ⟨_,_,_,_,_,_,_,k,_,l⟩ := allocation _ _ _ _ _ _ _ _ _ _ e
    rw [a] at l
    omega

theorem immediate (b m w j x cut seen ok n u)
    (h : assign b m w j x cut seen ok n = some u)
    (future : w.scope = .future) (law : w.terms.special = .ordinary)
    (delay : w.terms.waitUntil = none) :
    w.terms.agreed.earlier x.born = true ∧
    u.atStart = ⟨w.terms.seller,x.born⟩ ∧ u.acquired = ⟨w.terms.buyer,x.born⟩ ∧
    u.part.atDate = x.born := by
  obtain ⟨_,a,e⟩ := (checked ..).mp h
  have dt := a.2.2.2.1.2.2.1 future
  exact ⟨dt,Named.General.atBirth _ _ _ _ _ _ _ _ _ _ _ _ _ _ e
    (by simp [Moment.through,dt]) law delay⟩

theorem deferred (b m w j x cut seen ok n u t)
    (h : assign b m w j x cut seen ok n = some u)
    (law : w.terms.special = .ordinary) (delay : w.terms.waitUntil = some t)
    (a : w.terms.agreed.earlier t = true) (born : x.born.earlier t = true) :
    u.acquired = ⟨w.terms.buyer,t⟩ ∧ u.part.atDate = t := by
  have d := ((assign_iff ..).mp h).1
  have e : t = u.acquired.date := by
    simp only [whenAt,gate,law,delay,Option.getD,Option.map,maxTime,a,born,if_true,ite_self,Option.some.injEq] at d
    exact d
  obtain ⟨_,k,_,_,_,_,_,_,v,_⟩ := allocation _ _ _ _ _ _ _ _ _ _ h
  rw [e,← k]
  exact ⟨rfl,v⟩

theorem wiresValid (b m w j x cut seen ok n u)
    (h : assign b m w j x cut seen ok n = some u)
    (y) (i : y ∈ stock j.claims u.acquired.date) (p) (k : p ∈ wires j y u.acquired.date) :
    p.uid ≠ w.terms.id ∧ y.born.earlier p.time = true ∧ Qualifies y.right.b p := by
  obtain ⟨_,⟨⟨_,_,_,_,_,ids,pay⟩,_⟩,_⟩ := (assign_iff ..).mp h
  exact realWire _ _ _ pay ids _ i _ k



def choose (b : Boundary) (m : Method) (w : Clause) (j : Book)
    (cut seen : Moment) (ok : Bool) (n : Nat) :=
  match finalists b w (earlierCash w j) with
  | [x] => (assign b m w j x cut seen ok n).map fun u => (x,u)
  | _ => none

theorem choose_iff (b m w j cut seen ok n x u) :
    choose b m w j cut seen ok n = some (x,u) ↔
    assign b m w j x cut seen ok n = some u := by
  constructor
  · unfold choose
    split
    · rename_i y _
      cases k : assign b m w j y cut seen ok n <;> simp <;> rintro ⟨rfl,rfl⟩
      simp [k]
    simp
  intro h
  obtain ⟨_,a,_⟩ := (checked ..).mp h
  have e := (check_iff ..).mpr a
  simp only [check,Bool.and_eq_true,identifies,decide_eq_true_eq] at e
  simp [choose,e.2.1.2,h]

theorem possible (b m w j x cut seen ok n t)
    (dt : whenAt w.terms x x.born = some t) :
    (∃ u, choose b m w j cut seen ok n = some (x,u)) ↔
    Identified b m w j x t ∧ cut.through seen = true ∧ t.through cut = true ∧
    (∀ p ∈ j.cash, (p.deal,p.what.forKey) = pair x → p.time ≠ t) ∧
    Fits x (basis j x t) n .money ∧ Matches x.right (move w.terms x t) ∧
    x.right.char = .ordinary ∧ volume x.right.b t j.cash < x.right.b.units ∧
    0 < n ∧ ok = true := by
  simp only [choose_iff,onDate b m w j x cut seen ok n _ t dt,check_iff,Passage]
  constructor
  · rintro ⟨u,i,cs,free,f,⟨_,tc,r,_,k,_,p,yes,_⟩,_⟩
    change 0 < min (basis j x t).openAmount n at p
    simp only [amountAt,balance,settle] at p
    exact ⟨i,cs,tc,free,f,r,k,by omega,by omega,yes⟩
  rintro ⟨i,cs,tc,free,f,r,k,left,positive,yes⟩
  let y := (Live.remaining x (basis j x t)).right
  let v := splitAt y (move w.terms x t) (min y.b.units n)
  have openY : 0 < y.b.units := by
    change 0 < (basis j x t).openAmount
    simp only [amountAt,balance,settle]
    omega
  exact ⟨⟨⟨w.terms.seller,x.born⟩,⟨w.terms.buyer,t⟩,v⟩,i,cs,free,f,
    ⟨⟨t,rfl,by simp [Live.convey,move,Moment.through],tc⟩,tc,r,openY,k,⟨rfl,rfl,rfl,rfl⟩,
      show 0 < min y.b.units n by omega,yes,(split_iff ..).mp rfl⟩,rfl,rfl⟩

end Dogma.Cession.Prospect.Individual
