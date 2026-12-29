import Dogma.AbstainChoice
import Dogma.NoPositiveAct
import Dogma.DemandTime



set_option autoImplicit false
namespace Dogma.Alternative.Abstain

variable (h : History) (t : Moment) (r : Parts.Rules) (g : Parts.Trigger) (xs : List Event)



def required (a : Case) (proposal : List Act) := choice a 1 proposal

theorem required_iff (a : Case) (proposal) :
    required a proposal = true ↔ Admissible a ∧ ∃ i ∈ a.acts, proposal = [i] := by
  cases proposal with
  | nil => simp [required,choice]
  | cons i tail =>
    cases tail with
    | nil => simp [required,one,eq_comm (a:=i)]
    | cons j rest => simp [required,choice]

inductive Goal where
  | outstanding (menu : List Act)
  | fulfilled (subject : Act)
  deriving Repr, DecidableEq


def goal : Option Goal :=
  match inspect h t r g xs with
  | some (.power _) => some (.outstanding r.a.acts)
  | some (.fixed p) => some (.fulfilled p.act)
  | _ => none

def may (who : Person) (i : Act) :=
  inspect h t r g xs == some (.power who) && choice r.a 1 [i]

theorem pending_iff (menu) :
    goal h t r g xs = some (.outstanding menu) ↔
    Base h t r xs ∧ Checked h r g t ∧ Unused h t r g xs ∧ r.a.acts = menu := by
  have e : goal h t r g xs = some (.outstanding menu) ↔
      (∃ p, inspect h t r g xs = some (.power p)) ∧ r.a.acts = menu := by
    unfold goal
    cases inspect h t r g xs with
    | none => simp
    | some s => cases s <;> simp
  simp [e,inspect_iff,Determines,limit,Election,and_assoc]

theorem met_iff (i) :
    goal h t r g xs = some (.fulfilled i) ↔
    ∃ p, Base h t r xs ∧ Checked h r g p.time ∧ First h t r g xs p ∧ p.act = i := by
  have e : goal h t r g xs = some (.fulfilled i) ↔
      ∃ p, inspect h t r g xs = some (.fixed p) ∧ p.act = i := by
    unfold goal
    cases inspect h t r g xs with
    | none => simp
    | some s => cases s <;> simp
  simp only [e,inspect_iff,Determines,Election,limit,and_assoc]

theorem meets (i) (yes : goal h t r g xs = some (.fulfilled i)) :
    required r.a [i] = true := by
  obtain ⟨p,b,_,f,rfl⟩ := (met_iff ..).mp yes
  exact (one ..).mpr ⟨b.1.2.2.1,(atStake _ _ _ _ _ p f.1).1⟩

theorem may_iff (who i) :
    may h t r g xs who i = true ↔
    Base h t r xs ∧ Checked h r g t ∧ Unused h t r g xs ∧
    beforeChoice r.view.reading r.a t = who ∧ i ∈ r.a.acts := by
  simp only [may,Bool.and_eq_true,beq_iff_eq,inspect_iff,Determines,Election,limit,one]
  exact ⟨fun ⟨⟨b,c,n,p⟩,_,m⟩ => ⟨b,c,n,p,m⟩,
    fun ⟨b,c,n,p,m⟩ => ⟨⟨b,c,n,p⟩,b.1.2.2.1,m⟩⟩

theorem noReopening (p u) (was : inspect h t r g xs = some (.fixed p))
    (le : t.through u = true) (later : Base h u r xs) (who i) :
    may h u r g xs who i = false ∧ goal h u r g xs = some (.fulfilled p.act) := by
  simp [may,goal,persists _ _ _ _ _ _ _ was le later]



theorem silence (b : Base h t r []) (ok : Checked h r g t) (quiet : h.deeds = []) :
    goal h t r g [] = some (.outstanding r.a.acts) ∧
    (∀ p i, may h t r g [] p i = true ↔
      beforeChoice r.view.reading r.a t = p ∧ i ∈ r.a.acts) := by
  have unused : Unused h t r g [] := by
    rintro (x|⟨u,i⟩) k
    · have m := k.1
      cases m
    · obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := k
      have eq (j) (m : j ∈ r.a.acts) : j = i := by
        by_cases d : j = i
        · exact d
        · have bad := all j m d
          simp [Hit,quiet] at bad
      have count := b.1.2.2.1.2.2.1
      have diff := b.1.2.2.1.2.2.2.1
      cases e : r.a.acts with
      | nil => simp [e] at count
      | cons j tail =>
        cases tail with
        | nil => simp [e] at count
        | cons l rest =>
          rw [e] at diff
          have same := (eq j (by simp [e])).trans (eq l (by simp [e])).symm
          cases diff with
          | cons n _ => exact n (by simp [same])
  exact ⟨(pending_iff ..).mpr ⟨b,ok,unused,rfl⟩,
    fun p i => by simp only [may_iff,b,ok,unused,true_and]⟩



inductive Status where
  | positive (receipts : Parts.Receipts) (balance : Account)
  | restraint (state : Shop.State)
  | lateWords (state : Shop.State)
  deriving Repr, DecidableEq

def status : Pick → Status
  | .silent _ i => .restraint (progress r.a h t i)
  | .regular x =>
    if x.what.act.mode == .abstain then
      let s := progress r.a h t x.what.act
      if x.time.through h.start then .restraint s else .lateWords s
    else
      let ps := Parts.book r x.what.act (Parts.ordinary r x t) 0 (Parts.line r t xs)
      .positive ps (balance (owes r.a x.what.act) t ps)

def StatusOf : Pick → Status → Prop
  | .silent _ i, .restraint s => Progress r.a h t i s
  | .regular x, .restraint s =>
    x.what.act.mode = .abstain ∧ x.time.through h.start = true ∧ Progress r.a h t x.what.act s
  | .regular x, .lateWords s =>
    x.what.act.mode = .abstain ∧ h.start.earlier x.time = true ∧ Progress r.a h t x.what.act s
  | .regular x, .positive ps z =>
    x.what.act.mode = .doAct ∧
    Parts.Register r x.what.act (Parts.ordinary r x t) 0 (Parts.line r t xs) ps ∧
    ∃ n, Received (owes r.a x.what.act) t ps n ∧ Balances x.what.act.units n z
  | _,_ => False

theorem status_iff (p z) : status h t r xs p = z ↔ StatusOf h t r xs p z := by
  cases p with
  | silent u i => cases z <;> simp [status,StatusOf,progress_iff]
  | regular x =>
    have past : h.start.earlier x.time = true ↔ x.time.through h.start = false := by
      rw [← Bool.not_eq_true,Moment.before_iff,Moment.through_iff]; omega
    cases v : x.what.act.mode with
    | doAct =>
      cases z with
      | positive ps z =>
        simp only [status,v,StatusOf,← Parts.book_iff]
        change _ ↔ True ∧ _ ∧
          ∃ n, Received (owes r.a x.what.act) t ps n ∧ Balances (owes r.a x.what.act).units n z
        simp [← balance_iff]
        intro e; rw [e]
      | _ => simp [status,StatusOf,v]
    | abstain =>
      cases e : x.time.through h.start <;> cases z <;>
        simp [status,StatusOf,v,e,past,progress_iff]

def result : Option (Pick × Status) :=
  match inspect h t r g xs with
  | some (.fixed p) => some (p,status h t r xs p)
  | _ => none

theorem result_iff (p z) :
    result h t r g xs = some (p,z) ↔
      Base h t r xs ∧ Checked h r g p.time ∧ First h t r g xs p ∧ StatusOf h t r xs p z := by
  have k : result h t r g xs = some (p,z) ↔
      inspect h t r g xs = some (.fixed p) ∧ status h t r xs p = z := by
    unfold result
    cases inspect h t r g xs with
    | none => simp
    | some s =>
      cases s with
      | fixed q =>
        simp
        intro e; rw [e]
      | _ => simp
  simp only [k,inspect_iff,Determines,Election,limit,status_iff,and_assoc]




def response (a : Case) (p : Pick) : Status → Option Ask
  | .positive ps z =>
    match p with
    | .regular x => some (Parts.showAsk a (.fixed x ps z))
    | .silent .. => none
  | .restraint .completed => some .discharged
  | .restraint .upcoming | .restraint .stillRunning => some (.claim (owes a p.act))
  | _ => none

def ask : Option Ask :=
  match inspect h t r g xs with
  | some (.power who) => some (.selectOne who)
  | some (.fixed p) => response r.a p (status h t r xs p)
  | _ => none



def decideAt (rules : Parts.Rules) (cut : Moment) (events : List Event)
    (extra : Option (History × Parts.Trigger) := none) : Option Clock.Decision :=
  let old := Parts.decideAt rules cut events
  match extra with
  | none => some old
  | some (history,mode) =>
    match old with
    | .decided _ => (ask history cut rules mode events).map Clock.Decision.decided
    | error => some error

theorem legacy : decideAt r t xs = some (Parts.decideAt r t xs) := rfl

theorem whole (ok : Parts.Whole r xs) :
    decideAt r t xs = some (Clock.decideAt r.view r.a t xs) := by
  rw [legacy,Parts.conservative r t xs ok]

theorem decided_iff (q) :
    decideAt r t xs (some (h,g)) = some (.decided q) ↔ ask h t r g xs = some q := by
  have ready (yes : ask h t r g xs = some q) : ∃ z, Parts.decideAt r t xs = .decided z := by
    have b : Base h t r xs := by
      unfold ask at yes
      cases e : inspect h t r g xs with
      | none => rw [e] at yes; contradiction
      | some s => exact ((inspect_iff ..).mp e).1
    obtain ⟨y,e⟩ := (Parts.admittedHistory ..).mpr b.1
    unfold Parts.decideAt
    rw [e]
    exact ⟨_,rfl⟩
  unfold decideAt
  cases k : Parts.decideAt r t xs with
  | decided z => cases w : ask h t r g xs <;> simp [w]
  | _ =>
    constructor
    · intro e; cases e
    · intro e; obtain ⟨_,j⟩ := ready e; rw [k] at j; contradiction

theorem positive (all : ∀ i ∈ r.a.acts, i.mode = .doAct) (base : Base h t r xs) :
    decideAt r t xs (some (h,g)) = some (Parts.decideAt r t xs) := by
  have pos : ∃ i ∈ r.a.acts, i.mode = .doAct := by
    have k := base.1.2.2.1.2.2.1
    cases e : r.a.acts with
    | nil => simp [e] at k
    | cons i rest => exact ⟨i,by simp,all i (by simp [e])⟩
  obtain ⟨z,original⟩ := (Parts.admittedHistory ..).mpr base.1
  have e : Parts.decideAt r t xs =
      .decided (Parts.showAsk r.a (Parts.evaluate r t (Parts.line r t xs))) := by
    simp [Parts.decideAt,original]
  rw [e,decided_iff]
  cases w : Parts.winner r (Parts.line r t xs) with
  | none =>
    have k : inspect h t r g xs = some (.power (beforeChoice r.view.reading r.a t)) :=
      (mixedFree _ _ _ _ _ pos _).mpr ⟨base,(Parts.select_iff ..).mpr
        ⟨base.1,(Parts.nobody ..).mp w,rfl⟩⟩
    simp [ask,k,Parts.evaluate,w,Parts.showAsk]
  | some x =>
    have win := (Parts.winner_iff _ _ _ base.1.2.2.2.2).mp w
    have k := (mixed h t r g xs pos x).mpr ⟨base,win⟩
    have v := all _ (Parts.authorized _ _ _ win.2.1).2
    simp [ask,k,Parts.evaluate,w,status,v,response]

theorem negForm (ys x) (k : Parts.Eligible r ys x) (b : x.what.act.mode = .abstain) :
    Effective r.view r.a x.time x ∧ ¬∃ d, x.what.way = .conduct d := by
  cases e : x.what.way with
  | oral p z | written l =>
    exact ⟨by simpa [Parts.Eligible,e] using k,by simp [e]⟩
  | conduct d =>
    simp only [Parts.Eligible,e] at k
    obtain ⟨_,_,_,_,ps,reg,m,_⟩ := k
    obtain ⟨y,_,_,post⟩ := Parts.origin _ _ _ reg m
    have q := (Parts.posted_facts _ _ _ post).2.2.2.1
    have pos : x.what.act.mode = .doAct := q.2.2.1.2.2.1
    rw [b] at pos
    contradiction



def Timely (h : History) : Pick → Prop
  | .regular x => x.time.through h.start = true
  | .silent .. => True

theorem restraint_iff (p s) :
    result h t r g xs = some (p,.restraint s) ↔
    Base h t r xs ∧ Checked h r g p.time ∧ First h t r g xs p ∧
      p.act.mode = .abstain ∧ Timely h p ∧ Progress r.a h t p.act s := by
  rw [result_iff]
  cases p with
  | regular x => rfl
  | silent u i =>
    apply and_congr_right; intro _
    apply and_congr_right; intro _
    apply and_congr_right; intro f
    have k : i.mode = .abstain := f.1.1 i f.1.2.2.2.2.2.2.2.1
    simp [Pick.act,Timely,StatusOf,k]

theorem discharge_iff (p) :
    result h t r g xs = some (p,.restraint .completed) ↔
    Base h t r xs ∧ Checked h r g p.time ∧ First h t r g xs p ∧
      p.act.mode = .abstain ∧ Timely h p ∧ Kept r.a h t p.act := by
  rw [restraint_iff]
  exact and_congr_right fun b => by
    rw [← progress_iff,kept_iff _ _ _ _ (by simp [Moment.through,b.2.2.1])]

theorem discharge (p) (yes : result h t r g xs = some (p,.restraint .completed)) :
    decideAt r t xs (some (h,g)) = some (.decided .discharged) := by
  rw [decided_iff]
  unfold result at yes
  unfold ask
  cases eq : inspect h t r g xs with
  | none => simp [eq] at yes
  | some s =>
    cases s with
    | fixed q =>
      simp [eq] at yes
      simp [yes.2,response]
    | _ => simp [eq] at yes

theorem blockedByAct (p) (v : inspect h t r g xs = some (.fixed p))
    (neg : p.act.mode = .abstain) (did : Hit r.a h t p.act) :
    ask h t r g xs = none := by
  have bad : progress r.a h t p.act = .violation := (progress_iff ..).mpr did
  rw [ask,v]
  cases p with
  | silent u i => simp [Pick.act] at bad; simp [status,bad,response]
  | regular x =>
    simp [Pick.act] at bad neg
    cases w : x.time.through h.start <;> simp [status,neg,w,bad,response]



def demand (ds : List Demand) :=
  match ask h t r g xs with
  | some (.claim b) => ds == [b.answer]
  | _ => false

theorem demand_iff (ds) : demand h t r g xs ds = true ↔
    ∃ b, ask h t r g xs = some (.claim b) ∧ ds = [b.answer] := by
  unfold demand
  cases ask h t r g xs with
  | none => simp
  | some q => cases q <;> simp

theorem neverTogether (d e ds) : demand h t r g xs (d::e::ds) = false := by
  simp [← Bool.not_eq_true,demand_iff]

theorem current (p) (v : inspect h t r g xs = some (.fixed p))
    (neg : p.act.mode = .abstain) (whenChosen : Timely h p) (ds) :
    demand h t r g xs ds = true ↔
      (Progress r.a h t p.act .upcoming ∨ Progress r.a h t p.act .stillRunning) ∧
      ds = [⟨r.a.k,r.a.d,.abstain,p.act.object,p.act.units⟩] := by
  rw [demand_iff,ask,v,← progress_iff,← progress_iff]
  cases p with
  | regular x =>
    change x.what.act.mode = .abstain at neg
    change x.time.through h.start = true at whenChosen
    cases e : progress r.a h t x.what.act <;>
      simp [status,neg,whenChosen,e,Pick.act,response,Bond.answer,owes]
  | silent u i =>
    change i.mode = .abstain at neg
    cases e : progress r.a h t i <;>
      simp [status,neg,e,Pick.act,response,Bond.answer,owes]



theorem parties (d : Demand) (yes : demand h t r g xs [d] = true) :
    d.byWhom = r.a.k ∧ d.against = r.a.d ∧ d.byWhom ≠ r.a.d := by
  obtain ⟨b,asked,ds⟩ := (demand_iff ..).mp yes
  have eq := (List.cons.inj ds).1
  subst d
  unfold ask at asked
  cases e : inspect h t r g xs with
  | none => simp [e] at asked
  | some s =>
    have diff := Ne.symm ((inspect_iff ..).mp e).1.1.2.2.1.1
    cases s with
    | fixed p =>
      suffices aux : ∀ z, response r.a p z = some (.claim b) →
          b.creditor = r.a.k ∧ b.debtor = r.a.d from by
        simp only [e] at asked
        obtain ⟨k,f⟩ := aux _ asked
        exact ⟨k,f,fun q => diff (k.symm.trans q)⟩
      intro z
      cases z with
      | positive ps v =>
        cases p with
        | silent u i => simp [response]
        | regular x =>
          simp only [response,Parts.showAsk]
          split <;> simp <;> intro e <;> subst b <;> exact ⟨rfl,rfl⟩
      | restraint s =>
        cases s <;> simp [response] <;> intro e <;> subst b <;> exact ⟨rfl,rfl⟩
      | lateWords s => simp [response]
    | _ => simp [e] at asked




theorem fixedPeriod (i : Act) (s : DemandTime.Silence) (v : DemandTime.Clock)
    (terms : DemandTime.Terms) (u : Moment) (calls : List (Item DemandTime.Call))
    (date : terms.clause.fixed ≠ none) :
    DemandTime.insist s (owes r.a i) v terms t u calls = false := by
  rw [← Bool.not_eq_true,DemandTime.insist_iff]
  exact fun k => date k.2.1



def Missed : Prop :=
  holder r.view.reading r.a ≠ r.a.d ∧
  ∀ x ∈ Parts.line r t xs, x.time.through r.a.deadline = true →
    ¬ Parts.Eligible r (Parts.line r t xs) x

theorem debtorsTurn (away : holder r.view.reading r.a ≠ r.a.d) (u : Moment)
    (late : r.a.deadline.earlier u = true) : DAt r u := by
  have e : u.through r.a.deadline = false := by
    rw [← Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at late
    omega
  simp [DAt,beforeChoice,e,passes,away]

theorem noOldWay (miss : Missed t r xs) (all : Bans r.a) (only : r.view.after = .performance) :
    ∀ x ∈ Parts.line r t xs, ¬Parts.Eligible r (Parts.line r t xs) x := by
  intro x m k
  cases b : x.time.through r.a.deadline with
  | true => exact miss.2 x m b k
  | false =>
    have later : r.a.deadline.earlier x.time = true := by
      rw [Moment.before_iff]
      rw [← Bool.not_eq_true,Moment.through_iff] at b; omega
    have no := Returned.Negative.blocked r.view r.a x.time x all later miss.1 only
    have ok := (negForm _ _ _ k (all _ (Parts.authorized _ _ _ k).2)).1
    rw [(can_iff ..).mpr ok] at no
    contradiction

def Full : Prop :=
  ∀ j ∈ r.a.acts, Covered h.spans (.conduct r.a.d j.object) h.start h.stop



theorem afterMiss (miss : Missed t r xs) (all : Bans r.a)
    (only : r.view.after = .performance) (late : r.a.deadline.earlier h.start = true) (i) :
    result h t r .completion xs = some (.silent h.stop i,.restraint .completed) ↔
    Base h t r xs ∧ h.stop.through t = true ∧ Full h r ∧ Only r.a h h.stop i := by
  have no := noOldWay t r xs miss all only
  constructor
  · intro yes
    obtain ⟨b,c,f,_⟩ := (result_iff ..).mp yes
    have k := (atEnd h t r xs h.stop i).mp ((inspect_iff ..).mpr ⟨b,c,f⟩)
    exact ⟨b,k.2.2.1,k.2.2.2.2.2.2.1,k.2.2.2.2.2.2.2.1⟩
  · rintro ⟨b,e,w,o⟩
    have d := debtorsTurn r miss.1 _ late
    have u := debtorsTurn r miss.1 _ (Moment.trans late b.2.2.1)
    have pick := (atEnd h t r xs h.stop i).mpr
      ⟨b,rfl,e,all,d,u,w,o,fun x m k => (no x m k).elim⟩
    obtain ⟨_,c,f⟩ := (inspect_iff ..).mp pick
    exact (discharge_iff ..).mpr ⟨b,c,f,all i o.1,trivial,e,w i o.1,o.2.1⟩

theorem ambiguousAfter (miss : Missed t r xs) (all : Bans r.a)
    (only : r.view.after = .performance) (b : Base h t r xs)
    (late : r.a.deadline.earlier h.start = true) (e : h.stop.through t = true)
    (w : Full h r) (amb : Ambiguous r.a h h.stop) :
    inspect h t r g xs = some (.power r.a.d) ∧
    goal h t r g xs = some (.outstanding r.a.acts) ∧
    (∀ i ∈ r.a.acts, may h t r g xs r.a.d i = true) ∧
    result h t r g xs = none := by
  have no := noOldWay t r xs miss all only
  have n : Unused h t r g xs := by
    rintro (x|⟨u,i⟩) k
    · exact no x k.1 k.2
    · obtain ⟨_,_,_,le,_,_,_,o⟩ := k
      apply ambiguous_excludes _ _ _ _ i o
      obtain ⟨j,m,l,p,d,q,f⟩ := amb
      exact ⟨j,m,l,p,d,fun a => q (hit_stays _ _ _ _ _ le a),
        fun a => f (hit_stays _ _ _ _ _ le a)⟩
  have c : Checked h r g t := fun _ _ _ j m z a y _ => w j m z a y
  have start := b.2.2.1
  have later : r.a.deadline.earlier t = true := by
    simp only [Moment.before_iff,Moment.through_iff] at late start e ⊢
    omega
  have v := (returned h t r g xs r.a.d later miss.1).mpr ⟨b,c,n,rfl⟩
  exact ⟨v,(pending_iff ..).mpr ⟨b,c,n,rfl⟩,
    fun _ m => (may_iff ..).mpr ⟨b,c,n,debtorsTurn _ miss.1 _ later,m⟩,by simp [result,v]⟩



theorem gapAfter (miss : Missed t r xs) (all : Bans r.a)
    (only : r.view.after = .performance) (late : r.a.deadline.earlier h.start = true)
    (e : h.stop.through t = true) (gap : ¬Full h r) :
    inspect h t r .completion xs = none := by
  cases v : inspect h t r .completion xs with
  | none => rfl
  | some s =>
    obtain ⟨b,c,f⟩ := (inspect_iff ..).mp v
    have no : ¬Checked h r .completion t := by
      intro check
      have k := check all (debtorsTurn r miss.1 _ late)
        (.inr ⟨e,debtorsTurn r miss.1 _ (Moment.trans late b.2.2.1)⟩)
      simp only [endOfRace,if_neg miss.1] at k
      exact gap fun j m z l u => k j m z l u (Moment.inclusive u e)
    cases s with
    | power p | tie => exact (no c).elim
    | fixed p =>
      cases p with
      | silent u i => exact (gap ((atEnd ..).mp v).2.2.2.2.2.2.1).elim
      | regular x => exact (noOldWay _ _ _ miss all only x f.1.1 f.1.2).elim



theorem wordsAfter (i u key) (member : i ∈ r.a.acts)
    (away : holder r.view.reading r.a ≠ r.a.d)
    (late : r.a.deadline.earlier u = true) (early : u.earlier h.start = true)
    (seen : u.through t = true)
    (base : Base h t r [Returned.Negative.tell r.a i u key]) :
    let x := Returned.Negative.tell r.a i u key
    inspect h t r g [x] = some (.fixed (.regular x)) ↔ r.view.after = .expression := by
  intro x
  have line : Parts.line r t [x] = [x] := by
    simp [Parts.line,Clock.timeline,Clock.row,Clock.moment,x,Returned.Negative.tell,seen,
      Clock.add]
  have holderNow := debtorsTurn r away _ late
  have beg : r.a.fromTime.through u = true := Moment.inclusive base.1.2.2.1.2.1
    (by simp [Moment.through,late])
  have bad : u.through r.a.deadline = false := by
    rw [← Bool.not_eq_true,Moment.through_iff]
    rw [Moment.before_iff] at late; omega
  have rule : Parts.Eligible r [x] x ↔ r.view.after = .expression := by
    unfold DAt at holderNow
    simp [Parts.Eligible,x,Returned.Negative.tell,Effective,beg,bad,show u.through u = true from by simp [Moment.through],
      holderNow,base.1.2.2.1,member,Expressed,Speech,Target,base.1.2.2.1.1]
  rw [byEvent,line]
  constructor
  · exact fun v => rule.mp v.2.2.1.2.1
  · intro yes
    have c : Checked h r g u := by
      intro _ _ _ _ _ m l _ vis
      have b : m.through u = true := by
        simpa [endOfRace,away] using vis
      simp only [Moment.through_iff,Moment.before_iff] at l early b
      omega
    refine ⟨base,c,⟨List.mem_cons_self ..,rule.mpr yes,?_⟩,?_⟩
    · intro y j _
      have k : y = x := by simpa using j
      simp [k,Moment.through]
    · intro v j a
      have k := a.2.2.1
      change u.earlier v = true
      simp only [Moment.through_iff,Moment.before_iff] at early k ⊢
      omega




def sample (a : Case) (s e cut : Moment) (acts : List (Item Deed)) : History :=
  ⟨s,e,⟨.register a.deal a.debt,a.fromTime,cut⟩ ::
    a.acts.map (fun i => ⟨.conduct a.d i.object,s,e⟩),acts⟩

theorem sampleValid (s e) (ad : Admissible r.a)
    (units : ∀ j ∈ r.a.acts, j.mode = .abstain → j.units = 1)
    (start : r.a.fromTime.through s = true) (span : s.earlier e = true)
    (endBy : e.through t = true) (ds) (ord : Trace.Admissible ds) :
    Base (sample r.a s e t ds) t r [] ∧ Full (sample r.a s e t ds) r := by
  have a : s.through e = true := by simp [Moment.through,span]
  have b := Moment.inclusive start (Moment.inclusive a endBy)
  have old : Parts.Frame r t [] :=
    ⟨by simp,.nil,ad,b,by simp only [Parts.line,Clock.timeline]; exact .nil⟩
  refine ⟨⟨old,start,span,units,ord,by simp,?_,?_⟩,?_⟩
  · intro z j
    rcases List.mem_cons.mp j with w|w
    · exact w.symm ▸ b
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp w; exact a
  · exact fun _ l v => ⟨_,List.mem_cons_self ..,rfl,l,v⟩
  · intro j m _ l v
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,m,rfl⟩),rfl,l,v⟩



theorem noForcedDate (s e) (ad : Admissible r.a)
    (units : ∀ j ∈ r.a.acts, j.mode = .abstain → j.units = 1)
    (start : r.a.fromTime.through s = true) (span : s.earlier e = true)
    (endBy : e.through t = true) :
    goal (sample r.a s e t []) t r g [] = some (.outstanding r.a.acts) ∧
    (∀ p i, may (sample r.a s e t []) t r g [] p i = true ↔
      beforeChoice r.view.reading r.a t = p ∧ i ∈ r.a.acts) := by
  obtain ⟨b,w⟩ := sampleValid t r s e ad units start span endBy [] .nil
  exact silence _ _ _ _ b (fun _ _ _ j m z l v _ => w j m z l v) rfl

def doing (a : Case) (u : Moment) (o : Object) : Item Deed := ⟨1,0,u,⟨a.d,o⟩⟩

theorem eitherBan (s u e : Moment) (ad : Admissible r.a)
    (away : holder r.view.reading r.a ≠ r.a.d) (perf : r.view.after = .performance)
    (late : r.a.deadline.earlier s = true) (left : s.through u = true)
    (right : u.through e = true) (span : s.earlier e = true) (endBy : e.through t = true)
    (i j : Act) (menu : r.a.acts = [i,j] ∨ r.a.acts = [j,i])
    (ni : i.mode = .abstain) (nj : j.mode = .abstain)
    (si : i.units = 1) (sj : j.units = 1) (diff : i.object ≠ j.object) :
    let f := sample r.a s e t [doing r.a u j.object]
    result f t r .completion [] = some (.silent e i,.restraint .completed) ∧
    decideAt r t [] (some (f,.completion)) = some (.decided .discharged) := by
  intro f
  have mem (k) : k ∈ r.a.acts ↔ k = i ∨ k = j := by
    rcases menu with m|m <;> simp [m,or_comm]
  have b : Bans r.a := by
    intro k m
    rcases (mem k).mp m with rfl|rfl <;> assumption
  have units : ∀ k ∈ r.a.acts, k.mode = .abstain → k.units = 1 := by
    intro k m _
    rcases (mem k).mp m with rfl|rfl <;> assumption
  have start := Moment.inclusive ad.2.1 (show r.a.deadline.through s = true from
    by simp [Moment.through,late])
  have ok := sampleValid t r s e ad units start span endBy [doing r.a u j.object]
    (.cons _ _ .nil (by simp))
  have miss : Missed t r [] := ⟨away,by simp [Parts.line,Clock.timeline]⟩
  have o : Only r.a f e i := by
    refine ⟨(mem i).mpr (.inl rfl),?_,?_⟩
    · simp [Hit,f,sample,doing,Ne.symm diff]
    · intro k m d
      have eq := ((mem k).mp m).resolve_left d
      subst k
      exact ⟨doing r.a u j.object,List.mem_cons_self ..,rfl,rfl,left,right,right⟩
  have answer := (afterMiss f t r [] miss b perf late i).mpr ⟨ok.1,endBy,ok.2,o⟩
  exact ⟨answer,discharge _ _ _ _ _ _ answer⟩




theorem byBehavior (u i) :
    inspect h t r .first xs = some (.fixed (.silent u i)) ↔
      Base h t r xs ∧ Indicates h t r .first u i ∧
      (∀ j ∈ r.a.acts, Watched r.a h u j) ∧
      (∀ v, Mark r.a h .first v → h.start.through v = true →
        v.earlier u = true → Ambiguous r.a h v) ∧
      ∀ x ∈ Parts.line r t xs, Parts.Eligible r (Parts.line r t xs) x →
        u.earlier x.time = true := by
  constructor
  · intro yes
    obtain ⟨ind,w⟩ := provenPrefix _ _ _ _ _ _ _ yes
    obtain ⟨b,_,_,first⟩ := (exercised ..).mp yes
    refine ⟨b,ind,w,?_,fun x m y =>
      (first (.regular x) ⟨m,y⟩).resolve_left (by intro q; cases q)⟩
    intro v mark l before
    obtain ⟨all,_,_,endAt,vis,d,k,o⟩ := ind
    have le : v.through u = true := by simp [Moment.through,before]
    have kept : ¬Hit r.a h v i := fun m => o.2.1 (hit_stays _ _ _ _ _ le m)
    by_cases alt : ∃ j ∈ r.a.acts, j ≠ i ∧ ¬Hit r.a h v j
    · obtain ⟨j,n,diff,p⟩ := alt
      exact ⟨i,o.1,j,n,Ne.symm diff,kept,p⟩
    have prev : Indicates h t r .first v i := by
      refine ⟨all,mark,l,Moment.inclusive le endAt,Moment.inclusive le vis,d,
        throughout _ _ _ _ d k l le,o.1,kept,?_⟩
      intro j n diff
      rw [← hit_iff]
      exact Decidable.byContradiction fun m => alt ⟨j,n,diff,fun a => m ((hit_iff ..).mpr a)⟩
    rcases first (.silent v i) prev with eq|lt
    · have same := (Pick.silent.inj eq).1
      simp [same,Moment.earlier] at before
    · have bad := Moment.trans before lt
      simp [Moment.earlier,Pick.time] at bad
  · rintro ⟨b,ind,w,prior,words⟩
    apply (exercised ..).mpr
    refine ⟨b,?_,ind,?_⟩
    · intro _ _ _ j n z l e vis
      apply w j n z l e
      unfold endOfRace at vis
      split at vis
      · exact ((below ..).mp vis).1
      · exact vis
    · rintro (x|⟨v,j⟩) y
      · exact .inr (words x y.1 y.2)
      · obtain ⟨_,m,l,_,_,_,_,o⟩ := y
        rcases Moment.total u v with lt|eq|gt
        · exact .inr lt
        · subst v
          exact .inl (congrArg (Pick.silent u) (unique _ _ _ o ind.2.2.2.2.2.2.2))
        · exact (ambiguous_excludes _ _ _ (prior v m l gt) j o).elim




inductive Profile where
  | noneKept
  | oneKept (i : Act)
  | severalKept
  deriving Repr, DecidableEq

def profile : Option Profile :=
  if baseOK h t r xs && bans r.a && h.stop.through t &&
      r.a.acts.all (watched r.a h h.stop) then
    if several r.a h h.stop then some .severalKept
    else match survivors r.a h h.stop with
      | [] => some .noneKept
      | i::_ => some (.oneKept i)
  else none

def Describes : Profile → Prop
  | .noneKept => ∀ i ∈ r.a.acts, Hit r.a h h.stop i
  | .oneKept i => Only r.a h h.stop i
  | .severalKept => Ambiguous r.a h h.stop

theorem profile_iff (z) :
    profile h t r xs = some z ↔ Base h t r xs ∧ Bans r.a ∧
      h.stop.through t = true ∧ Full h r ∧ Describes h r z := by
  have watch : r.a.acts.all (watched r.a h h.stop) = true ↔ Full h r := by
    simp only [List.all_eq_true,watched_iff]
    exact ⟨fun m j k v l u => m j k v l u u,
      fun m j k v l u _ => m j k v l u⟩
  have guard : (baseOK h t r xs && bans r.a && h.stop.through t &&
      r.a.acts.all (watched r.a h h.stop)) = true ↔
      (Base h t r xs ∧ Bans r.a ∧ h.stop.through t = true ∧ Full h r) := by
    simp only [Bool.and_eq_true,base_iff,bans_iff,watch,and_assoc]
  have empty : survivors r.a h h.stop = [] ↔ (∀ i ∈ r.a.acts, Hit r.a h h.stop i) := by
    constructor
    · intro k i m
      rw [← hit_iff]
      apply Decidable.byContradiction
      intro d
      have j := (survives r.a h h.stop i).mpr ⟨m,fun f => d ((hit_iff ..).mpr f)⟩
      rw [k] at j; cases j
    · intro k
      cases e : survivors r.a h h.stop with
      | nil => rfl
      | cons a as =>
        have x := (survives r.a h h.stop a).mp (by rw [e]; simp)
        exact (x.2 (k _ x.1)).elim
  unfold profile
  split
  · next ok =>
    obtain ⟨b,a,e,f⟩ := guard.mp ok
    simp only [b,a,e,f,true_and]
    split
    · next yes =>
      have amb := (several_iff ..).mp yes
      have no : ¬∀ i ∈ r.a.acts, Hit r.a h h.stop i := by
        obtain ⟨i,m,_,_,_,no,_⟩ := amb
        exact fun k => no (k i m)
      cases z <;> simp [Describes,no,amb,ambiguous_excludes _ _ _ amb]
    · next no =>
      have notMany := mt (several_iff ..).mpr no
      cases k : survivors r.a h h.stop with
      | nil =>
        have all := empty.mp k
        have none (i) : ¬ Only r.a h h.stop i := fun o => o.2.1 (all i o.1)
        cases z <;> simp [Describes,notMany,all,none] <;> exact all
      | cons i is =>
        have x := (survives r.a h h.stop i).mp (by rw [k]; simp)
        have only : Only r.a h h.stop i := by
          refine ⟨x.1,x.2,?_⟩
          intro j m d
          rw [← hit_iff]
          exact Decidable.byContradiction fun bad =>
            notMany ⟨i,x.1,j,m,Ne.symm d,x.2,fun y => bad ((hit_iff ..).mpr y)⟩
        have noAll : ¬∀ j ∈ r.a.acts, Hit r.a h h.stop j := fun a => x.2 (a i x.1)
        cases z with
        | oneKept j =>
          simp only [Describes,Option.some.injEq,Profile.oneKept.injEq]
          exact ⟨fun eq => eq ▸ only,unique _ _ _ only⟩
        | _ => simp [Describes,notMany,noAll]
  · next bad =>
    constructor
    · intro y; cases y
    · rintro ⟨b,a,e,w,_⟩
      exact (bad (guard.mpr ⟨b,a,e,w⟩)).elim

theorem sole_iff (miss : Missed t r xs) (all : Bans r.a)
    (only : r.view.after = .performance) (late : r.a.deadline.earlier h.start = true) (i) :
    result h t r .completion xs = some (.silent h.stop i,.restraint .completed) ↔
      profile h t r xs = some (.oneKept i) := by
  rw [afterMiss h t r xs miss all only late,profile_iff]
  simp only [Describes,all,true_and]



theorem paid_iff (miss : Missed t r xs) (all : Bans r.a)
    (only : r.view.after = .performance) (late : r.a.deadline.earlier h.start = true) :
    decideAt r t xs (some (h,.completion)) = some (.decided .discharged) ↔
    ∃ i, profile h t r xs = some (.oneKept i) := by
  constructor
  · intro yes
    rw [decided_iff] at yes
    unfold ask at yes
    cases k : inspect h t r .completion xs with
    | none => simp [k] at yes
    | some s =>
      cases s with
      | power p | tie => simp [k] at yes
      | fixed p =>
        cases p with
        | regular x =>
          have f := ((byEvent ..).mp k).2.2.1
          exact (noOldWay t r xs miss all only x f.1 f.2.1).elim
        | silent u i =>
          obtain ⟨b,_,e,_,_,_,w,o,_⟩ := (atEnd ..).mp k
          exact ⟨i,(profile_iff ..).mpr ⟨b,all,e,w,o⟩⟩
  · rintro ⟨i,z⟩
    exact discharge _ _ _ _ _ _ ((sole_iff _ _ _ _ miss all only late i).mpr z)






def Mandate (s e : Moment) (ds : List (Item Deed)) : Prop :=
  ∃ i ∈ r.a.acts, ∃ day : Nat, ∀ n ≥ day,
    goal (sample r.a s e ⟨n,0⟩ ds) ⟨n,0⟩ r g xs = some (.fulfilled i)

def Continues (s e : Moment) (ds : List (Item Deed)) : Prop :=
  ∃ day : Nat, ∀ n ≥ day, Base (sample r.a s e ⟨n,0⟩ ds) ⟨n,0⟩ r xs




theorem mandate_iff (s e ds) :
    Mandate r g xs s e ds ↔ Continues r xs s e ds ∧
      ∃ u p, Base (sample r.a s e u ds) u r xs ∧ First (sample r.a s e u ds) u r g xs p := by
  constructor
  · rintro ⟨i,_,day,stable⟩
    constructor
    · refine ⟨day,?_⟩
      intro n later
      obtain ⟨_,ok,_⟩ := (met_iff ..).mp (stable n later)
      exact ok
    · obtain ⟨p,ok,_,f,_⟩ := (met_iff ..).mp (stable day (Nat.le_refl day))
      exact ⟨_,p,ok,f⟩
  · rintro ⟨⟨day,ok⟩,u,p,old,win⟩
    refine ⟨p.act,(atStake _ _ _ _ _ p win.1).1,max day (u.day+1),?_⟩
    intro n hn
    let v : Moment := ⟨n,0⟩
    let file := sample r.a s e v ds
    have base : Base file v r xs := ok n (by omega)
    have le : u.through v = true := (Moment.through_iff ..).mpr (.inl (by simp [v]; omega))
    have b : Base file u r xs :=
      ⟨old.1,base.2.1,base.2.2.1,base.2.2.2.1,base.2.2.2.2.1,base.2.2.2.2.2.1,
        base.2.2.2.2.2.2.1,fun z a y => base.2.2.2.2.2.2.2 z a (Moment.inclusive y le)⟩
    have c : Checked file r g p.time := by
      intro _ _ _ j m z l w _
      exact ⟨_,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j,m,rfl⟩),rfl,l,w⟩
    have was : inspect file u r g xs = some (.fixed p) :=
      (inspect_iff ..).mpr ⟨b,c,win⟩
    exact (noReopening file u r g xs p v was le base r.a.d p.act).2

theorem passiveForever (s e) (ad : Admissible r.a)
    (units : ∀ j ∈ r.a.acts, j.mode = .abstain → j.units = 1)
    (start : r.a.fromTime.through s = true) (span : s.earlier e = true) :
    Continues r [] s e [] ∧ ¬Mandate r g [] s e [] := by
  constructor
  · refine ⟨e.day+1,?_⟩
    intro n later
    exact (sampleValid ⟨n,0⟩ r s e ad units start span
      ((Moment.through_iff ..).mpr (.inl later)) [] .nil).1
  · rintro ⟨_,_,day,k⟩
    let n := max day (e.day+1)
    have le : e.through ⟨n,0⟩ = true := (Moment.through_iff ..).mpr (.inl (by simp [n]; omega))
    have none := (noForcedDate ⟨n,0⟩ r g s e ad units start span le).1
    have impossible := k n (by simp [n]; omega)
    rw [none] at impossible
    cases impossible

end Dogma.Alternative.Abstain
