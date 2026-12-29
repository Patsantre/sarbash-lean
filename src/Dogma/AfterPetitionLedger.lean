import Dogma.JoinedCoverReport
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000




namespace Dogma.Joined.Payments.AfterPetition

def prior (b : File) : File :=
  ⟨b.original,b.more.filter fun x => x.time.earlier b.original.court.filed⟩

def later (b : File) :=
  b.more.filter fun x => !x.time.earlier b.original.court.filed

def Fits (f : Events) (x : Item Delivery) :=
  x.what.giver = f.principal.debtor ∧ 0 < x.what.units ∧
  x.time.earlier f.closing.when = true ∧
  ∀ e ∈ f.history, x.uid ≠ e.uid ∧ x.time ≠ e.time

def fits (f : Events) (x : Item Delivery) :=
  x.what.giver == f.principal.debtor && decide (0 < x.what.units) &&
  x.time.earlier f.closing.when &&
  f.history.all fun e => x.uid != e.uid && x.time != e.time

def Sound (b : File) :=
  b.original.Admissible ∧ Trace.Admissible (b.original.cash::b.more) ∧
  ∀ x ∈ b.more, Fits b.original x

def bad (b : File) := b.more.filter fun x => !fits b.original x

def issue (b : File) : Option Issue :=
  if b.original.gate ≠ .ready then some (.original b.original.gate)
  else if Trace.ordered (b.original.cash::b.more) = false then some .orderOrId
  else if bad b = [] then none else some (.badRows (bad b))

theorem fits_iff (f x) : fits f x = true ↔ Fits f x := by
  simp [fits,Fits,List.all_eq_true,and_assoc]

theorem check (b : File) : issue b = none ↔ Sound b := by
  have e : bad b = [] ↔ ∀ x ∈ b.more, Fits b.original x := by
    simp [bad,List.filter_eq_nil,←fits_iff]
  simp only [Sound,←e,←Events.supported,←Trace.ordered_iff,issue]
  cases b.original.gate <;> cases Trace.ordered (b.original.cash::b.more) <;>
    by_cases s : bad b = [] <;> simp [s]

def AllBefore (b : File) := ∀ x ∈ b.more, x.time.earlier b.original.court.filed = true

theorem oldDomain (b : File) : Regular b ↔ Sound b ∧ AllBefore b := by
  constructor
  · rintro ⟨g,t,r⟩
    exact ⟨⟨g,t,fun x m => ⟨(r x m).1,(r x m).2.1,(r x m).2.2.2⟩⟩,
      fun x m => (r x m).2.2.1⟩
  · rintro ⟨⟨g,t,r⟩,a⟩
    exact ⟨g,t,fun x m => ⟨(r x m).1,(r x m).2.1,a x m,(r x m).2.2⟩⟩

theorem oldFilters (b : File) (h : AllBefore b) :
    prior b = b ∧ later b = [] ∧ issue b = reason b := by
  have aux (xs : List (Item Delivery))
      (s : ∀ x ∈ xs, x.time.earlier b.original.court.filed = true) :
      xs.filter (fun x => x.time.earlier b.original.court.filed) = xs ∧
      xs.filter (fun x => !x.time.earlier b.original.court.filed) = [] ∧
      xs.filter (fun x => !fits b.original x) = xs.filter (fun x => !valid b.original x) := by
    induction xs with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons x xs ih =>
      obtain ⟨u,v,w⟩ := ih (fun y m => s y (List.mem_cons_of_mem _ m))
      have k := s x (List.mem_cons_self ..)
      have e : fits b.original x = valid b.original x := by simp [fits,valid,k]
      simp [List.filter,k,u,v,e,w]
  obtain ⟨u,v,w⟩ := aux _ h
  exact ⟨by rw [prior,u],v,by rw [issue,bad,w];rfl⟩

theorem priorOK (b : File) (h : Sound b) : Regular (prior b) := by
  refine ⟨h.1,?_,?_⟩
  · have t := h.2.1
    cases t with
    | cons _ _ s k =>
      exact .cons _ _ (Trace.ordered_subset s _) (fun x m => k x (List.mem_filter.mp m).1)
  · intro x m
    obtain ⟨w,t⟩ := List.mem_filter.mp m
    exact ⟨(h.2.2 x w).1,(h.2.2 x w).2.1,t,(h.2.2 x w).2.2⟩

theorem partition (b : File) (h : Sound b) :
    (prior b).more ++ later b = b.more := by
  have a := h.2.1
  cases a with
  | cons _ _ t _ => exact Payments.splitAt _ _ t

theorem between (b : File) (h : Sound b) (x : Item Delivery) :
    x ∈ later b ↔ x ∈ b.more ∧ b.original.court.filed.earlier x.time = true ∧
      x.time.earlier b.original.closing.when = true := by
  let f := b.original
  have m : (⟨4,f.principal.deal,f.court.filed,.demand⟩ : Item Events.Kind) ∈ f.history := by
    simp only [Events.history,Events.pair,Joint.append]
    right
    split <;> simp
  rw [later,List.mem_filter,Bool.not_eq_true']
  constructor
  · rintro ⟨w,t⟩
    have r := h.2.2 x w
    refine ⟨w,?_,r.2.2.1⟩
    rcases Moment.total x.time f.court.filed with a|a|a
    · exact False.elim (Bool.eq_false_iff.mp t a)
    · exact False.elim ((r.2.2.2 _ m).2 a)
    · exact a
  · rintro ⟨w,t,_⟩
    refine ⟨w,Bool.eq_false_iff.mpr ?_⟩
    intro q
    simp only [Moment.before_iff] at q t
    omega



theorem testBefore (f : Events) (h : f.Admissible) :
    f.testAt.earlier f.court.filed = true := by
  have g := (Trace.ordered_iff _).mpr h.1.1
  have tail {α : Type} (xs ys : List (Item α)) (t : Trace.ordered (xs++ys)=true) :
      Trace.ordered ys=true := by
    induction xs with
    | nil => exact t
    | cons x xs ih =>
      rw [List.cons_append,Trace.ordered,Bool.and_eq_true] at t
      exact ih t.2
  have start (a d : Item Events.Kind) : a ∈ Events.pair a d := by
    unfold Events.pair
    split <;> simp
  simp only [Events.history,List.append_assoc,List.cons_append,List.nil_append] at g
  rw [Trace.ordered,Bool.and_eq_true] at g
  have u := tail _ _ g.2
  cases t : f.letter.what.received with
  | none =>
    simp only [t,List.nil_append,Trace.ordered,Bool.and_eq_true,List.all_eq_true] at u
    simpa [Events.testAt,t] using (u.1 _ (start _ _)).2
  | some a =>
    simp only [t,List.cons_append,List.nil_append,Trace.ordered,Bool.and_eq_true,List.all_eq_true] at u
    simpa [Events.testAt,t] using (u.2.1 _ (start _ _)).2



structure Journal where
  snapshot : Conclusion
  tail : Tape
  deriving Repr, DecidableEq

def Journal.atFiling (z : Journal) := z.snapshot.secondPart.balance
def Journal.final (z : Journal) := z.tail.balance
def Journal.receipts (z : Journal) :=
  z.snapshot.firstPart.entries ++ z.snapshot.secondPart.entries ++ z.tail.entries

def extend (b : File) (y : Conclusion) : Journal :=
  ⟨y,applyAll b.original y.secondPart.balance (later b)⟩

def record (b : File) (p : Plan) := extend b (result (prior b) p)

def Recorded (b : File) (p : Plan) (z : Journal) :=
  Sound b ∧ b.original.other.noBar.allows p.noBar = true ∧
  Valid (prior b) p z.snapshot ∧ Accounts b.original z.atFiling (later b) z.tail

theorem record_iff (b p z) :
    Recorded b p z ↔ Sound b ∧ b.original.other.noBar.allows p.noBar = true ∧ record b p = z := by
  rcases z with ⟨y,t⟩
  constructor
  · rintro ⟨g,a,v,k⟩
    have eq := (result_iff _ (priorOK b g) _ _).mpr v
    change result (prior b) p = y at eq
    subst y
    have s := (books _ _ _ ((run_iff _ _ _).mpr ⟨priorOK b g,a,v⟩)).2.2.2.2.2.2.2.1
    exact ⟨g,a,congrArg (Journal.mk _) ((tape_iff _ g.1 _ s _ _).mpr k)⟩
  · rintro ⟨g,a,e⟩
    have v := (result_iff _ (priorOK b g) p _).mp rfl
    have s := (books _ _ _ ((run_iff _ _ _).mpr ⟨priorOK b g,a,v⟩)).2.2.2.2.2.2.2.1
    rw [← e]
    exact ⟨g,a,v,(tape_iff _ g.1 _ s _ _).mp rfl⟩

variable {b : File} {p : Plan} {z : Journal}

theorem Recorded.before (h : Recorded b p z) :
    (p,z.snapshot) ∈ (Payments.evaluate (prior b)).decisions :=
  (run_iff ..).mpr ⟨priorOK b h.1,h.2.1,h.2.2.1⟩

theorem Recorded.safe (h : Recorded b p z) : z.atFiling.Safe :=
  (books _ _ _ h.before).2.2.2.2.2.2.2.1

theorem Recorded.continueFrom (h : Recorded b p z) :
    applyAll b.original z.atFiling (later b) = z.tail :=
  (tape_iff _ h.1.1 _ h.safe _ _).mpr h.2.2.2

theorem Recorded.tailFacts (h : Recorded b p z) :
    z.tail.entries.map Receipt.actual = later b ∧
    taken z.tail.entries + idle z.tail.entries = sent (later b) ∧
    taken z.tail.entries + z.final.openDebt = z.atFiling.openDebt ∧
    z.final.secured = min z.atFiling.secured z.final.openDebt ∧ z.final.Safe := by
  have k := total b.original _ h.safe (later b)
  rw [h.continueFrom] at k
  exact k

theorem Recorded.order (h : Recorded b p z) :
    z.receipts.map Receipt.actual = b.original.cash::b.more ∧
    (∀ e ∈ z.snapshot.firstPart.entries, e.actual.time.earlier b.original.testAt = true) ∧
    (∀ e ∈ z.snapshot.secondPart.entries, b.original.testAt.earlier e.actual.time = true ∧
      e.actual.time.earlier b.original.court.filed = true) ∧
    (∀ e ∈ z.tail.entries, b.original.court.filed.earlier e.actual.time = true ∧
      e.actual.time.earlier b.original.closing.when = true) := by
  obtain ⟨m,l,r,_⟩ := chronology _ _ _ h.before
  refine ⟨?_,l,?_,?_⟩
  · rw [Journal.receipts,List.map_append,m,h.tailFacts.1,List.cons_append,partition b h.1]
    rfl
  · intro e w
    have k : e.actual ∈ late (prior b) := by
      rw [← (books _ _ _ h.before).2.1]
      exact List.mem_map.mpr ⟨e,w,rfl⟩
    exact ⟨r e w,(List.mem_filter.mp (List.mem_filter.mp k).1).2⟩
  · intro e w
    have k : e.actual ∈ later b := by
      rw [← h.tailFacts.1]
      exact List.mem_map.mpr ⟨e,w,rfl⟩
    exact ((between _ h.1 _).mp k).2

theorem Recorded.once (h : Recorded b p z) (id : Key) :
    ((z.receipts.map Receipt.actual).filter (fun e => e.uid == id)).length ≤ 1 := by
  rw [h.order.1]
  have t := h.1.2.1
  generalize b.original.cash::b.more = xs at t ⊢
  induction t with
  | nil => exact Nat.zero_le _
  | cons x xs _ s ih =>
    by_cases e : x.uid = id
    · have no : xs.filter (fun x => x.uid == id) = [] := by
        rw [List.filter_eq_nil]
        intro y m
        simp [←e,Ne.symm (s y m).1]
      simp [List.filter,e,no]
    · have no : (x.uid == id) = false := Bool.eq_false_iff.mpr (by simpa using e)
      simpa [List.filter,no] using ih

theorem Recorded.eachCash (h : Recorded b p z) (e : Receipt) (w : e ∈ z.receipts) :
    (e.addressed = true ↔ Directed b.original e.actual) ∧
    e.used + e.unapplied = e.actual.what.units ∧
    (0 < e.used → Directed b.original e.actual) ∧
    ∃ a : Balance, a.Safe ∧ e.used + e.after.openDebt = a.openDebt ∧
      Personal.Cash.Keep a.openDebt a.secured e.used e.after.secured ∧
      e.after.secured = min a.secured e.after.openDebt := by
  have k : (e.addressed = true ↔ Directed b.original e.actual) ∧
      e.used + e.unapplied = e.actual.what.units ∧ (0 < e.used → Directed b.original e.actual) ∧
      e.after.Safe ∧ ∃ a : Balance, a.Safe ∧ Proper b.original a e.actual e := by
    rw [Journal.receipts,Joint.append,Joint.append] at w
    rcases w with m|m
    · exact everyReceipt _ _ _ h.before e m
    · rw [← h.continueFrom] at m
      exact individual _ h.1.1 _ h.safe _ _ m
  obtain ⟨a,u,d,_,c,s,_,_,_,_,l,r⟩ := k
  have eq := (allocation .free _ _ _ _ s (by omega)).mpr r
  simp only [insured] at eq
  exact ⟨a,u,d,c,s,l,(Personal.Cash.Limit.remaining _ _ _ _ s).mpr eq.symm,by omega⟩


def Journal.paid (z : Journal) :=
  taken z.snapshot.firstPart.entries + taken z.snapshot.secondPart.entries + taken z.tail.entries

def Journal.excess (z : Journal) :=
  idle z.snapshot.firstPart.entries + idle z.snapshot.secondPart.entries + idle z.tail.entries

theorem Recorded.books (h : Recorded b p z) :
    z.paid + z.excess = sent (b.original.cash::b.more) ∧
    z.paid + z.snapshot.setoff.used + z.final.openDebt = b.original.principal.amount ∧
    z.snapshot.setoff.used + z.snapshot.ended = b.original.other.amount ∧
    z.snapshot.setoff.used ≤ z.snapshot.setoff.available ∧
    (0 < z.snapshot.setoff.used → b.original.letter.what.received = some b.original.testAt) ∧
    Setoff b.original p z.snapshot.firstPart.balance z.snapshot.setoff := by
  obtain ⟨_,_,x,y,w,k,t,_⟩ := Payments.books _ _ _ h.before
  have u := h.tailFacts.2.1
  have v := h.tailFacts.2.2.1
  have e : z.snapshot.written = z.atFiling.openDebt := h.2.2.1.2.2.2.2.1
  have sum (xs ys : List (Item Delivery)) : sent (xs ++ ys) = sent xs + sent ys := by
    induction xs with
    | nil => simp [sent]
    | cons _ _ ih => simp [sent,ih,Nat.add_assoc]
  have eq : sent (b.original.cash::b.more) =
      sent ((prior b).original.cash::(prior b).more) + sent (later b) := by
    rw [← sum,List.cons_append,partition b h.1]; rfl
  change _ = b.original.principal.amount at y
  unfold Journal.paid Journal.excess
  exact ⟨by omega,by omega,w,k,t,h.2.2.1.2.2.1⟩

theorem Recorded.cover (h : Recorded b p z) :
    z.atFiling.secured = min (Backstop.afterSetoff b.original p z.snapshot) z.atFiling.openDebt ∧
    z.final.secured = min (Backstop.afterSetoff b.original p z.snapshot) z.final.openDebt ∧
    z.final.secured ≤ z.atFiling.secured ∧ z.atFiling.secured ≤ b.original.security.limit ∧
    z.atFiling.secured - z.final.secured =
      taken z.tail.entries - (z.atFiling.openDebt - z.atFiling.secured) := by
  have k := (Backstop.adjusted _ _ _ h.before).2
  have e : z.snapshot.written = z.atFiling.openDebt := h.2.2.1.2.2.2.2.1
  rw [e] at k
  change z.atFiling.secured = min (Backstop.afterSetoff b.original p z.snapshot) _ at k
  have l : Backstop.afterSetoff b.original p z.snapshot ≤ b.original.security.limit := by
    unfold Backstop.afterSetoff
    cases p.toward <;> simp [Nat.sub_le]
  have v := h.tailFacts.2.2.1
  have r := h.tailFacts.2.2.2.1
  have s : z.atFiling.secured ≤ z.atFiling.openDebt := h.safe
  exact ⟨k,by omega,by omega,by omega,by omega⟩

theorem Recorded.faceGap (h : Recorded b p z) :
    z.final.secured < min b.original.security.limit z.final.openDebt ↔
    p.toward = .covered ∧ 0 < z.snapshot.setoff.used ∧
    b.original.security.limit - z.snapshot.setoff.used < z.final.openDebt := by
  have pos : 0 < b.original.security.limit := h.1.1.2.1.2.2.1
  rw [h.cover.2.1]
  cases e : p.toward <;> simp [Backstop.afterSetoff,e] <;> omega

theorem Recorded.noOffset (h : Recorded b p z) (e : z.snapshot.setoff.used = 0) :
    z.final.secured = min b.original.security.limit (b.original.principal.amount - z.paid) ∧
    Personal.Cash.Keep b.original.principal.amount b.original.security.limit z.paid z.final.secured := by
  have s := h.books.2.1
  have c : Backstop.afterSetoff b.original p z.snapshot = b.original.security.limit := by
    unfold Backstop.afterSetoff
    cases p.toward <;> simp [e]
  have q := h.cover.2.1
  rw [c] at q
  rw [Personal.Cash.Limit.remaining _ _ _ _ (b.original.face h.1.1).2.1]
  exact ⟨by omega,by omega⟩




def hit (cap j : Nat) (a d : Balance) : Nat :=
  if cap-a.secured ≤ j ∧ j < cap-d.secured then 1 else 0

def hits (cap j : Nat) (a : Balance) : List Receipt → Nat
  | [] => 0
  | r::rs => hit cap j a r.after + hits cap j r.after rs

theorem hit_add (cap j : Nat) (a d e : Balance)
    (l : d.secured ≤ a.secured) (r : e.secured ≤ d.secured) :
    hit cap j a d + hit cap j d e = hit cap j a e := by
  unfold hit
  repeat' first | split | omega

theorem segment (cap j : Nat) {f a xs t} (k : Accounts f a xs t) :
    t.balance.secured ≤ a.secured ∧ hits cap j a t.entries = hit cap j a t.balance := by
  induction k with
  | nil => simp [hits,hit]; split <;> omega
  | @cons a x _xs e rs c ok _ ih =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,s,_⟩ := ok
    change c.secured ≤ e.after.secured ∧ hits cap j e.after rs = hit cap j e.after c at ih
    change c.secured ≤ a.secured ∧ hits cap j a (e::rs) = hit cap j a c
    rw [hits,ih.2]
    exact ⟨by omega,hit_add _ _ _ _ _ (by omega) ih.1⟩

def Journal.charges (f : Events) (z : Journal) (j : Nat) :=
  let y := z.snapshot
  let c := f.security.limit
  hits c j (first f) y.firstPart.entries +
  hit c j y.firstPart.balance y.setoff.rest +
  hits c j y.setoff.rest y.secondPart.entries +
  hits c j z.atFiling z.tail.entries

theorem Recorded.chargedOnce (h : Recorded b p z) (j : Nat) :
    z.charges b.original j = if j < b.original.security.limit-z.final.secured then 1 else 0 := by
  let c := b.original.security.limit
  have a := segment c j h.2.2.1.2.1
  have d := segment c j h.2.2.1.2.2.2.1
  have t := segment c j h.2.2.2
  have u : z.snapshot.setoff.rest.secured ≤ z.snapshot.firstPart.balance.secured := by
    obtain ⟨_,_,_,_,_s,_⟩ := h.books.2.2.2.2.2.2.2.2.2
    omega
  change z.snapshot.firstPart.balance.secured ≤ c ∧
    hits c j (first b.original) _ = hit c j (first b.original) _ at a
  change z.atFiling.secured ≤ z.snapshot.setoff.rest.secured ∧
    hits c j _ _ = hit c j _ z.atFiling at d
  change z.final.secured ≤ z.atFiling.secured ∧ hits c j _ _ = hit c j _ z.final at t
  dsimp only [Journal.charges]
  rw [a.2,d.2,t.2]
  rw [hit_add c j (first b.original) _ _ a.1 u,hit_add c j (first b.original) _ _ (Nat.le_trans u a.1) d.1,
    hit_add c j (first b.original) _ _ (Nat.le_trans d.1 (Nat.le_trans u a.1)) t.1]
  simp [hit,first,c]

end Dogma.Joined.Payments.AfterPetition
