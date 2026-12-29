import Dogma.PendingPortionAnswer

set_option autoImplicit false
namespace Dogma.PendingPortion

open Optional Optional.Time Optional.Demand Optional.Filing
open Optional.Filing.Nominal.Presentation
open Series (size)

variable {f : File} {b q : Tender} {o : Turn} {u : Series.Unit} {r : Rule} {y : Report}

theorem facts (p : PairOK f b q) (h : read o u r f q = some y) :
    Opening o f b q y.atOffer ∧ Result u r f b q y := by
  obtain ⟨_,rfl⟩ := (read_eq _ _ _ _ _ _ _ p.head).mp h
  exact ⟨(opening_iff ..).mp rfl,verified p o u r⟩



def BasisFor (f : File) (q : Tender) :=
  ∃ k ∈ f.parts.provisions, (f.parts.sources = .citation ∨ k.basis ≠ .act) ∧
    Instalments.Matches q.offer k

private theorem reason (c : Countable f q) (short : size q < face f)
    (ord : f.parts.threshold = .ordinary) :
    Instalments.Due f.parts (debt f) q.offer ↔ BasisFor f q := by
  have ne : q.offer.what.units ≠ (debt f).units := Nat.ne_of_lt short
  have d := c.2.resolve_left (fun j => ne j.2)
  change Instalments.Divisible (f.parts.forDebt (debt f)) q.offer at d
  simp [Instalments.Due,BasisFor,ne,d,ord]



theorem duties (p : PairOK f b q) (h : read o u r f q = some y)
    (ord : f.parts.threshold = .ordinary) :
    (y.firstDuty = .yes ↔ Window r f.i b.start ∧ BasisFor f b) ∧
    (y.secondDuty = .yes ↔ Window r f.i b.start ∧
      (BasisFor f q ∨ u = .residual ∧ Prior o f b q ∧ size b + size q = face f)) := by
  obtain ⟨j,k⟩ := facts p h
  obtain ⟨_,l,_,m⟩ := p.parts
  rw [k.first.1,k.second.1,Ground,reason p.left l ord,reason p.right m ord]
  have e : size q = y.atOffer.openAmount ↔ Prior o f b q ∧ size b + size q = face f := by
    rcases j with ⟨t,j⟩|⟨t,j⟩
    · rw [and_iff_right t,← (settle_iff ..).mpr j]
      simp only [settle]
      omega
    · rw [← (settle_iff ..).mpr j]
      simp [settle,t,Nat.ne_of_lt m]
  rw [e]
  exact ⟨Iff.rfl,Iff.rfl⟩



theorem dutyAtOffer (o u r f q d k) (ord : f.parts.threshold = .ordinary) :
    (∃ y, read o u r f q = some y ∧ y.secondDuty = .yes ∧ y.chooser = d ∧
      q.offer.what.giver = d ∧ q.offer.what.recipient = k) ↔
    ∃ b, PairOK f b q ∧ f.i.a.d = d ∧ f.i.a.k = k ∧ Window r f.i b.start ∧
      (BasisFor f q ∨ u = .residual ∧ Prior o f b q ∧ size b + size q = face f) := by
  constructor
  · rintro ⟨y,h,v,_,a,g⟩
    obtain ⟨b,p⟩ := (available ..).mp ⟨_,h⟩
    have sides := (Filing.quantity f q p.right).1.2.2.1
    exact ⟨b,p,sides.1.trans a,sides.2.1.trans g,(duties p h ord).2.mp v⟩
  · rintro ⟨b,p,rfl,rfl,w,g⟩
    have sides := (Filing.quantity f q p.right).1.2.2.1
    have h := p.run o u r
    exact ⟨_,h,(duties p h ord).2.mpr ⟨w,g⟩,(verified p o u r).chooser,
      sides.1.symm,sides.2.1.symm⟩

theorem contract (p : PairOK f b q) (h : read o u r f q = some y)
    (ord : f.parts.threshold = .ordinary) (window : Window r f.i b.start)
    (terms : ∀ t ∈ [b,q], ∃ k ∈ f.parts.provisions, k.basis = .terms ∧
      Instalments.Matches t.offer k) :
    y.firstDuty = .yes ∧ y.secondDuty = .yes := by
  have yes (t) (m : t ∈ [b,q]) : BasisFor f t := by
    obtain ⟨k,s,a,v⟩ := terms t m
    exact ⟨k,s,.inr (by simp [a]),v⟩
  have d := duties p h ord
  exact ⟨d.1.mpr ⟨window,yes b (by simp)⟩,d.2.mpr ⟨window,.inl (yes q (by simp))⟩⟩

theorem noEarlier (c : Coincides b q) : ¬ Series.Before b q.offer.time := by
  obtain ⟨e,k,t⟩ := c
  rintro ⟨d,j,v⟩
  cases Option.some.inj (j.symm.trans k)
  simp [t,Moment.before_iff] at v



theorem tie_iff {z} (p : PairOK f b q) (t : Taken f b) (c : Coincides b q)
    (a : read .receiptFirst u r f q = some y) (d : read .offerFirst u r f q = some z)
    (ord : f.parts.threshold = .ordinary) :
    y.atOffer = settle (face f) (size b) ∧ z.atOffer = settle (face f) 0 ∧
    y.firstDuty = z.firstDuty ∧ y.balance = z.balance ∧
    ((y.secondDuty = .yes ∧ z.secondDuty ≠ .yes) ↔
      u = .residual ∧ Window r f.i b.start ∧ size b + size q = face f ∧ ¬ BasisFor f q) := by
  have x : Prior .receiptFirst f b q := ⟨t,.inr ⟨rfl,c⟩⟩
  have n : ¬ Prior .offerFirst f b q := by simp [Prior,noEarlier c]
  have diff := (duties p a ord).2
  have same := (duties p d ord).2
  simp only [x,n,true_and,false_and,and_false,or_false] at diff same
  obtain ⟨_,rfl⟩ := (read_eq _ _ _ _ _ _ _ p.head).mp a
  obtain ⟨_,rfl⟩ := (read_eq _ _ _ _ _ _ _ p.head).mp d
  refine ⟨?_,?_,rfl,rfl,?_⟩
  · simp [report,previous,prior_iff,x,Series.paid]
  · simp [report,previous,prior_iff,n,Series.paid]
  · rw [diff,Ne,same]
    constructor
    · rintro ⟨⟨w,g⟩,k⟩
      have no := fun i => k ⟨w,i⟩
      exact ⟨(g.resolve_left no).1,w,(g.resolve_left no).2,no⟩
    · rintro ⟨unit,w,full,no⟩
      exact ⟨⟨w,.inr ⟨unit,full⟩⟩,fun i => no i.2⟩

private theorem counted {n : Nat} {t : Bool} (a : Quantity f b n) (v : t = true ↔ Taken f b) :
    n = (if t then size b else 0) := by
  rcases a with ⟨k,rfl⟩|⟨k,rfl⟩
  · rw [if_pos (v.mpr k)]
  · have ne : t ≠ true := by
      intro e
      obtain ⟨_,j,_⟩ := v.mp e
      rw [k] at j
      contradiction
    rw [if_neg ne]

theorem conservation {a} (p : PairOK f b q) (k : Result u r f b q y)
    (e : y.balance = some a) :
    a.extra = 0 ∧ a.credited + a.openAmount = face f ∧
    a.credited = (if y.firstTaken then size b else 0) +
      (if y.secondTaken then size q else 0) := by
  obtain ⟨n,m,l,g,v⟩ := (k.final a).mp e
  rw [counted l k.received,counted g k.receivedNext] at v
  have cap := p.limit
  obtain ⟨a1,a2,a3⟩ := v
  have lim : (if y.firstTaken then size b else 0) +
      (if y.secondTaken then size q else 0) ≤ face f := by
    split <;> split <;> omega
  exact ⟨by omega,a1,by omega⟩



theorem exhausted_iff (p : PairOK f b q) (k : Result u r f b q y) :
    (∃ a, y.balance = some a ∧ a.openAmount = 0) ↔
    Taken f b ∧ Taken f q ∧ size b + size q = face f := by
  constructor
  · rintro ⟨a,e,n⟩
    obtain ⟨_,v,c⟩ := conservation p k e
    obtain ⟨_,l,_,g⟩ := p.parts
    rw [← k.received,← k.receivedNext]
    cases j : y.firstTaken <;> cases i : y.secondTaken <;> simp [j,i] at c ⊢ <;> omega
  · rintro ⟨t,s,e⟩
    refine ⟨settle (face f) (size b + size q),(k.final _).mpr
      ⟨_,_,.inl ⟨t,rfl⟩,.inl ⟨s,rfl⟩,(settle_iff ..).mp rfl⟩,?_⟩
    simp [settle,e]

theorem wrongLink {e : Step} (p : PairOK f b q) (k : Result u r f b q y)
    (j : q.acceptance = some e) (link : e.what.responseTo = some b.offer.uid) :
    y.secondTaken = false ∧ y.balance = none := by
  have n : ¬ Taken f q := by
    rintro ⟨d,g,_,a,_⟩
    cases Option.some.inj (g.symm.trans j)
    exact p.different (Option.some.inj (a.symm.trans link))
  refine ⟨Bool.eq_false_iff.mpr (mt k.receivedNext.mp n),?_⟩
  cases z : y.balance with
  | none => rfl
  | some a =>
    obtain ⟨_,_,_,m,_⟩ := (k.final a).mp z
    simp [Quantity,n,j] at m



private theorem strictPast {s xs} (h : Series.Settled f s xs q) :
    ∀ a ∈ xs, Taken f a ∧ Series.Before a q.offer.time := by
  induction h with
  | now => simp
  | @more a xs q _ _ t e _ ih =>
    intro d m
    rcases List.mem_cons.mp m with rfl|w
    · refine ⟨t,?_⟩
      cases xs with
      | nil => exact e
      | cons c cs =>
        obtain ⟨⟨j,k,_,_,v,_⟩,i⟩ := ih c (by simp)
        obtain ⟨l,u,z⟩ := i
        have eq : l = j := Option.some.inj (u.symm.trans k)
        subst l
        obtain ⟨g,r,x⟩ := e
        refine ⟨g,r,Moment.trans x ?_⟩
        change c.offer.time.earlier q.offer.time = true
        simp only [Moment.through_iff,Moment.before_iff] at v z ⊢
        omega
    · exact ih d w

theorem legacyMissing (p : PairOK f b q)
    (n : ¬ (Taken f b ∧ Series.Before b q.offer.time)) (u r s xs) :
    Series.read u r f s xs q = none := by
  cases w : Series.read u r f s xs q with
  | none => rfl
  | some z =>
    have old := (Series.facts w).1
    have k := Option.some.inj (p.head.symm.trans old.2.1)
    cases xs with
    | nil => exact False.elim (p.different (congrArg (fun a : Tender => a.offer.uid) k.symm))
    | cons a tail =>
      change b = a at k
      subst a
      exact False.elim (n (strictPast old.2.2.2.1 b (by simp)))



theorem legacyDomain (u r f s b q) :
    (∃ z, Series.read u r f s [b] q = some z) ↔
      PairOK f b q ∧ b.start = s ∧ Taken f b ∧ Series.Before b q.offer.time := by
  rw [Series.available]
  constructor
  · rintro ⟨a,h,k,g,d,l⟩
    obtain ⟨t,v⟩ := strictPast g b (by simp)
    obtain ⟨i,c,_⟩ := (Series.each g).2 b (by simp)
    have lt : b.offer.time.earlier q.offer.time = true := by
      obtain ⟨e,j,_,_,x,_⟩ := t
      obtain ⟨m,y,z⟩ := v
      cases Option.some.inj (y.symm.trans j)
      simp only [Moment.through_iff,Moment.before_iff] at x z ⊢
      omega
    exact ⟨⟨a,h,k,(Series.each g).1.trans i.symm,lt,c,d,by simpa [Series.paid] using l⟩,i,t,v⟩
  · rintro ⟨p,rfl,t,e⟩
    exact ⟨p.found,p.head,p.unique,.more rfl p.left t e (.now p.same),p.right,
      by simpa [Series.paid] using p.limit⟩



theorem legacy_iff (p : PairOK f b q) (h : read o u r f q = some y) (z) :
    Series.read u r f b.start [b] q = some z ↔
      Taken f b ∧ Series.Before b q.offer.time ∧ y.line = z := by
  by_cases i : Taken f b ∧ Series.Before b q.offer.time
  · obtain ⟨t,e⟩ := i
    have k := (Series.available u r ..).mp ((legacyDomain ..).mpr ⟨p,rfl,t,e⟩)
    have pr : Prior o f b q := ⟨t,.inl e⟩
    obtain ⟨_,rfl⟩ := (read_eq _ _ _ _ _ _ _ p.head).mp h
    have m := Nat.le_of_lt p.parts.2.1
    rw [Series.read,if_pos ((Series.book_iff ..).mpr k),Option.some.injEq,
      and_iff_right t,and_iff_right e]
    simp [Report.line,report,previous,prior_iff,pr,total,took_iff,t,Series.paid,
      settle,Nat.min_eq_right m]
  · rw [legacyMissing p i]
    exact iff_of_false (by simp) (fun j => i ⟨j.1,j.2.1⟩)



theorem single {s z} (h : Series.read u r f s [] b = some z) (n : b.acceptance = none) :
    z.taken = false ∧ z.account = some ⟨0,face f,0⟩ ∧ 0 < face f := by
  obtain ⟨p,_,_,k,v⟩ := Series.facts h
  refine ⟨Bool.eq_false_iff.mpr ?_,(v _).mpr (.inr ⟨n,?_⟩),(Series.nonempty p).2.1⟩
  · intro g
    obtain ⟨_,a,_⟩ := k.mp g
    rw [n] at a
    contradiction
  · simp [face,settle,Series.paid]

end Dogma.PendingPortion
