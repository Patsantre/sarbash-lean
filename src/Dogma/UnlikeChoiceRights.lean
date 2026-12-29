import Dogma.UnlikeChoice




set_option autoImplicit false
namespace Dogma.UnlikeChoice
open Alternative MixedElection MixedElection.History

variable (h : History)


def Since (x : Event) (s : Moment) :=
  h.m.date.through s = true ∧ x.time.through s = true ∧ (s = h.m.date ∨ s = x.time)

theorem since_iff (x s) : h.start x = s ↔ Since h x s := by
  have antisym (a b : Moment) (u : a.through b = true) (v : b.through a = true) : a = b := by
    cases a; cases b; simp only [Moment.through_iff] at *; simp; omega
  unfold History.start Since
  split
  · next e =>
    have p : x.time.through h.m.date = true := by
      rw [Moment.before_iff] at e; rw [Moment.through_iff]; omega
    refine ⟨fun k => by subst s; exact ⟨by simp [Moment.through],p,.inl rfl⟩,?_⟩
    rintro ⟨a,_,rfl|rfl⟩
    · rfl
    · exact antisym _ _ a p
  · next e =>
    have p : h.m.date.through x.time = true := by
      rw [Moment.before_iff] at e; rw [Moment.through_iff]; omega
    refine ⟨fun k => by subst s; exact ⟨p,by simp [Moment.through],.inr rfl⟩,?_⟩
    rintro ⟨_,b,rfl|rfl⟩
    · exact antisym _ _ b p
    · rfl



def Selected (o : Both.Order) (x : Event) (p : Power) (s : Moment) :=
  Both.Fixed h o x ∧ Authority h.v (Both.source h o x) x.time p ∧
  Since h x s ∧ ¬h.PaidBefore x ∧ ¬h.PaidAfter x

theorem bound_iff (o x p s b) :
    (o,Finding.bound x p s (some b)) ∈ pairs h ↔
    Ready h ∧ Selected h o x p s ∧ b = owes h.now x.what.act := by
  simp [represented,Both.Permitted,History.Balance,Selected,←since_iff,and_assoc,
    and_left_comm,and_comm,eq_comm]

theorem commonSubject (b : Bond) : common h = some (.afterTransfer (.claim b)) ↔
    Ready h ∧ ∀ o, ∃ x p s, Selected h o x p s ∧ b = owes h.now x.what.act := by
  rw [common_iff]
  have each (o) : (∃ f, (o,f) ∈ pairs h ∧ f.forOld = .afterTransfer (.claim b)) ↔
      ∃ x p s, (o, Finding.bound x p s (some b)) ∈ pairs h := by
    constructor
    · rintro ⟨f,m,k⟩
      cases f with
      | bound x p s r =>
        cases r with
        | none => simp [Finding.forOld] at k
        | some q =>
          simp [Finding.forOld] at k
          exact ⟨x,p,s,k ▸ m⟩
      | _ => simp [Finding.forOld] at k
    · rintro ⟨x,p,s,m⟩; exact ⟨_,m,rfl⟩
  simp only [each,bound_iff]
  constructor
  · intro a
    obtain ⟨_,_,_,g,_⟩ := a .speechFirst
    refine ⟨g,fun o => ?_⟩
    obtain ⟨x,p,s,_,w⟩ := a o
    exact ⟨x,p,s,w⟩
  · rintro ⟨g,a⟩ o
    obtain ⟨x,p,s,w⟩ := a o
    exact ⟨x,p,s,g,w⟩

def parcel (a : Act) : Cession.Share :=
  Cession.splitAt (Transfer.original (file h.f a.units) a) h.m a.units

def active (a : Act) : Finding → Bool
  | .openChoice _ => choice h.now 1 [a]
  | .bound x _ _ (some _) => x.what.act == a
  | _ => false

def inspect (o : Both.Order) (a : Act) : Option (Finding × Cession.Share) := do
  let z ← run h o
  if active h a z then some (z,parcel h a) else none

theorem inspect_iff (o a z r) : inspect h o a = some (z,r) ↔
    (o,z) ∈ pairs h ∧ active h a z = true ∧ r = parcel h a := by
  rw [member,inspect]
  cases k : run h o with
  | none => simp
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind]
    by_cases e : f = z
    · subst f; cases e : active h a z <;> simp [e,eq_comm]
    · split <;> simp [e]

theorem open_iff (o a p r) : inspect h o a = some (.openChoice p,r) ↔
    Ready h ∧ Both.Free h o ∧ Authority h.v h.now h.t p ∧ a ∈ h.old.acts ∧ r = parcel h a := by
  simp only [inspect_iff,represented,Both.Permitted,active,one]
  exact ⟨fun ⟨⟨g,v,w⟩,⟨_,m⟩,e⟩ => ⟨g,v,w,m,e⟩,
    fun ⟨g,v,w,m,e⟩ => ⟨⟨g,v,w⟩,⟨g .successor,m⟩,e⟩⟩

theorem selected_iff (o a x p s b r) :
    inspect h o a = some (.bound x p s (some b),r) ↔
    Ready h ∧ Selected h o x p s ∧ x.what.act = a ∧ b = owes h.now a ∧ r = parcel h a := by
  simp only [inspect_iff,bound_iff,active,beq_iff_eq]
  constructor
  · rintro ⟨⟨g,w,e⟩,rfl,m⟩; exact ⟨g,w,rfl,e,m⟩
  · rintro ⟨g,w,rfl,e,m⟩; exact ⟨⟨g,w,e⟩,rfl,m⟩



theorem identity (o a z r) (out : inspect h o a = some (z,r)) :
    let f := file h.f a.units
    a ∈ h.old.acts ∧ 0 < a.units ∧
    Cession.Change (Transfer.original f a) (Transfer.source f) h.m.date h.f.permitted r ∧
    r.prior.b.units = 0 ∧ r.acquired.b = owes h.now a ∧
    Cession.Content (owes h.old a) r.acquired.b ∧
    r.acquired.b.debtor = h.m.debtor ∧ r.acquired.b.creditor = h.m.next ∧
    r.acquired.b.deal = h.m.deal ∧ r.acquired.b.key = h.m.key ∧
    r.acquired.b.conduct = a.mode ∧ r.acquired.b.object = a.object ∧
    r.acquired.b.units = a.units ∧ r.acquired.terms = h.f.terms ∧
    r.source = h.m.id ∧ r.atDate = h.m.date := by
  obtain ⟨m,w,rfl⟩ := (inspect_iff ..).mp out
  obtain ⟨g,k⟩ := (represented ..).mp m
  have i : a ∈ h.old.acts := by
    cases z with
    | openChoice p => exact ((one ..).mp w).2
    | satisfiedBefore _ _ => simp [active] at w
    | bound x p s b =>
      cases b with
      | none => simp [active] at w
      | some b =>
        simp only [active,beq_iff_eq] at w
        rw [←w]
        exact (Both.actor k.1).2.1
  obtain ⟨y,c,u,_,_,_,_,id⟩ := preserved h.f a (fullTitle h g) i
  have eq : parcel h a = y := by
    obtain ⟨_,_,_,_,_,_,_,_,v⟩ := c
    have e := (Cession.split_iff ..).mpr v
    simpa [parcel,Cession.count,file,Transfer.source,Transfer.original,owes] using e
  have key := title h g
  exact ⟨i,(show Admissible h.old from g .original).2.2.2.2.1 a i,eq.symm ▸ c,
    by rw [eq]; exact u,rfl,by rw [eq]; exact id,key.2.2.1,rfl,key.1,key.2.1,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem actor (o x p s) (g : Ready h) (c : Selected h o x p s) :
    p.person = x.what.actor ∧ x.what.act ∈ h.old.acts ∧
    x.deal = h.m.deal ∧ x.what.debt = h.m.key := by
  obtain ⟨w,i,d,k⟩ := Both.actor c.1
  rw [←(authority h o x p g).mpr c.2.1]
  exact ⟨w,i,d.trans (title h g).1,k.trans (title h g).2.1⟩

theorem onlyChosen (o x p s) (g : Ready h) (c : Selected h o x p s) (a : Act) :
    (∃ z r, inspect h o a = some (z,r)) ↔ a = x.what.act := by
  have m := (bound_iff h o x p s _).mpr ⟨g,c,rfl⟩
  constructor
  · rintro ⟨z,r,out⟩
    obtain ⟨k,q,_⟩ := (inspect_iff ..).mp out
    rw [unique h o _ _ k m] at q
    exact ((beq_iff_eq ..).mp q).symm
  · rintro rfl
    exact ⟨_,_,(inspect_iff ..).mpr ⟨m,by simp [active],rfl⟩⟩



def carry (p : Power) : Power :=
  {p with person := if p.person = h.old.k then h.m.next else p.person}

theorem powerMoves (g : Ready h) (u : Moment) :
    power h.v h.now u = carry h (power h.v h.old u) := by
  have a : Admissible h.old := g .original
  have b : Admissible h.now := g .successor
  have ne : h.old.d ≠ h.old.k := a.1
  have nk : h.m.next ≠ h.old.d := Ne.symm b.1
  have reasonEq : reason h.v h.now u = reason h.v h.old u := rfl
  have term : h.now.deadline = h.old.deadline := rfl
  have grant : h.now.grantTo = h.old.grantTo := rfl
  have d : h.now.d = h.old.d := rfl
  have k : h.now.k = h.m.next := rfl
  simp only [power,carry,reasonEq,Power.mk.injEq,and_true]
  unfold beforeChoice passes holder
  rw [term,grant,d,k]
  cases q : h.old.grantTo with
  | none => cases u.through h.old.deadline <;> simp [ne]
  | some w =>
    obtain ⟨s,t⟩ := w
    cases t with
    | creditor =>
      cases u.through h.old.deadline <;> cases e : admitted h.v.reading s <;>
        simp [e,ne,Ne.symm ne,nk]
    | outsider j =>
      obtain ⟨dj,kj⟩ := a.2.2.2.2.2 s j q
      cases u.through h.old.deadline <;> cases e : admitted h.v.reading s <;>
        simp [e,ne,dj,kj]

theorem menu (o a p) (g : Ready h) (old : Authority h.v h.old h.t p) :
    inspect h o a = some (.openChoice (carry h p),parcel h a) ↔
    Both.Free h o ∧ a ∈ h.old.acts := by
  have now : Authority h.v h.now h.t (carry h p) :=
    (power_iff _ _ _ _ (g .successor)).mp (by
      rw [powerMoves h g,(power_iff _ _ _ _ (g .original)).mpr old])
  simp [open_iff,g,now]

theorem retained (o a) (g : Ready h) (d : h.old.grantTo = none)
    (t : h.t.through h.old.deadline = true) :
    inspect h o a = some (.openChoice ⟨h.old.d,.defaultDebtor⟩,parcel h a) ↔
      Both.Free h o ∧ a ∈ h.old.acts := by
  have now : Authority h.v h.now h.t ⟨h.old.d,.defaultDebtor⟩ := ⟨Or.inl d,t,rfl⟩
  simp [open_iff,g,now]

theorem late (o a) (g : Ready h) (d : h.old.grantTo = none)
    (t : h.old.deadline.earlier h.t = true) :
    inspect h o a = some (.openChoice ⟨h.m.next,.debtorLate⟩,parcel h a) ↔
      Both.Free h o ∧ a ∈ h.old.acts := by
  have now : Authority h.v h.now h.t ⟨h.m.next,.debtorLate⟩ := ⟨Or.inl d,t,rfl⟩
  simp [open_iff,g,now]

theorem noDelivery (a : Case) (x y : Event) (t : Moment) (ban : x.what.act.mode = .abstain) :
    ¬Performed a x t y := by
  rintro ⟨_,_,_,_,_,d,_,q,_⟩
  have bad : x.what.act.mode = .doAct := q.2.2.1.2.2.1
  rw [ban] at bad
  contradiction

theorem restraint (x : Event) (ban : x.what.act.mode = .abstain) :
    ¬h.PaidBefore x ∧ ¬h.PaidAfter x := by
  constructor
  · rintro ⟨y,_,q⟩; exact noDelivery _ _ _ _ ban q
  · rintro ⟨y,_,q|⟨_,q⟩⟩ <;> exact noDelivery _ _ _ _ ban q

theorem restraint_iff (o x p s b r) (ban : x.what.act.mode = .abstain) :
    inspect h o x.what.act = some (.bound x p s (some b),r) ↔
    Ready h ∧ Both.Fixed h o x ∧ Authority h.v (Both.source h o x) x.time p ∧
    Since h x s ∧ b = owes h.now x.what.act ∧ r = parcel h x.what.act := by
  simp [selected_iff,Selected,(restraint h x ban).1,(restraint h x ban).2,and_assoc]



theorem noConduct (o x d) (ban : x.what.act.mode = .abstain)
    (w : x.what.way = .conduct d) : ¬ Both.Fixed h o x := by
  rintro (u|⟨_,u⟩)
  · exact noDelivery _ _ _ _ ban (History.deliverySelf u.2.1 w)
  · rcases u.2.1 with v|⟨_,_,v⟩ <;>
      exact noDelivery _ _ _ _ ban (History.deliverySelf v w)

theorem noSubstitution (o x p s) (g : Ready h) (c : Selected h o x p s)
    (y : Event) (diff : y.what.act ≠ x.what.act) :
    ¬ h.Payment x y ∧ ¬Both.Fixed h o y := by
  constructor
  · rintro (v|⟨_,v⟩) <;> exact diff v.2.2.2.2.1
  · intro v
    have same := Option.some.inj (((picked h o y (g .order)).mpr v).symm.trans
      ((picked h o x (g .order)).mpr c.1))
    exact diff (congrArg (fun z : Event => z.what.act) same)


def advance (x : Event) : History := {h with t := x.time, xs := h.xs ++ [x]}

private theorem filtered (p : Event → Bool) (xs : List Event) (x : Event) :
    (xs ++ [x]).filter p = xs.filter p ++ (if p x then [x] else []) := by
  induction xs with
  | nil => cases e : p x <;> simp [List.filter,e]
  | cons y ys ih => cases e : p y <;> simp [List.filter,e,ih]

private theorem more (p q : Event → Bool) (xs : List Event) (x : Event)
    (agree : ∀ y ∈ xs, q y = p y) :
    (xs ++ [x]).find? q = match xs.find? p with
      | some z => some z
      | none => if q x then some x else none := by
  induction xs with
  | nil => cases e : q x <;> simp [List.find?,e]
  | cons y ys ih =>
    have same := agree y (by simp)
    have rest := ih (fun z m => agree z (List.mem_cons_of_mem _ m))
    cases e : p y <;> simp [List.find?,same,e,rest]

theorem stepPick (o) (x : Event) (g : Ready h) (later : h.t.earlier x.time = true) :
    Both.pick (advance h x) o = match Both.pick h o with
      | some y => some y
      | none => if (advance h x).candidate x then some x else none := by
  have m : h.m.date.through h.t = true := (g .period).2
  have k : h.m.date.earlier x.time = true := by
    rw [Moment.through_iff] at m
    rw [Moment.before_iff] at later ⊢
    omega
  have le : h.t.through x.time = true := by
    rw [Moment.before_iff] at later; rw [Moment.through_iff]; omega
  have r : Both.later h o x = true := by simp [Both.later,k]
  have l : Both.prior h o x ≠ true := by rw [Ne,Both.exactlyOne,r]; decide
  have first : Both.first (advance h x) o = Both.first h o := by
    change ((h.xs ++ [x]).filter (Both.prior h o)).find? (can h.v h.old h.m.date) = _
    rw [filtered,if_neg l,List.append_nil]; rfl
  have right : Both.right (advance h x) o = Both.right h o ++ [x] := by
    change (h.xs ++ [x]).filter (Both.later h o) = _
    rw [filtered,if_pos r]; rfl
  have stable (y) (i : y ∈ Both.right h o) : (advance h x).candidate y = h.candidate y := by
    have past := (g .entries y (List.mem_filter.mp i).1).2.2.1
    have same (a) : can h.v a x.time y = can h.v a h.t y := by
      simp [can,Moment.inside,past,Moment.inclusive past le]
    change (can h.v h.now x.time y || (h.protectedOld y &&
      y.what.actor == beforeChoice h.v.reading h.now y.time && can h.v h.old x.time y)) = _
    rw [same,same]; rfl
  rw [Both.pick,first,Both.second,right,more _ _ _ _ stable,Both.pick]
  cases Both.first h o <;> rfl

theorem locked (o) (x y : Event) (g : Ready h) (later : h.t.earlier x.time = true)
    (ok : Ready (advance h x)) (was : Both.Fixed h o y) :
    Both.Fixed (advance h x) o y ∧ Both.who (advance h x) o y = Both.who h o y ∧
    (advance h x).start y = h.start y := by
  refine ⟨(picked _ _ _ (ok .order)).mp ?_,rfl,rfl⟩
  rw [stepPick h o x g later,(picked _ _ _ (g .order)).mpr was]

def Oral (x : Event) (recipient : Person) (both : Bool) :=
  x.deal = h.old.deal ∧ x.what.debt = h.old.debt ∧
  x.what.actor = beforeChoice h.v.reading h.now x.time ∧ x.what.act ∈ h.old.acts ∧
  Speech h.v h.now x ∧ Target h.now x.what.actor recipient both



theorem step_iff (o) (x : Event) (toId : Person) (both : Bool) (z : Finding)
    (g : Ready h) (v : Both.Free h o) (later : h.t.earlier x.time = true)
    (w : x.what.way = .oral toId both) :
    run (advance h x) o = some z ↔ Ready (advance h x) ∧
    ((Oral h x toId both ∧
      z = .bound x (power h.v h.now x.time) x.time (some (owes h.now x.what.act))) ∨
     (¬Oral h x toId both ∧ z = .openChoice (power h.v h.now x.time))) := by
  let k := advance h x
  have m : h.m.date.through h.t = true := (g .period).2
  have after : h.m.date.earlier x.time = true := by
    rw [Moment.through_iff] at m
    rw [Moment.before_iff] at later ⊢; omega
  have side : Both.prior h o x ≠ true := by
    rw [Ne,Both.exactlyOne]; simp [Both.later,after]
  have who : Both.who k o x = power h.v h.now x.time := by
    change power h.v (if Both.prior h o x then h.old else h.now) x.time = _
    rw [if_neg side]
  have start : k.start x = x.time := by
    have no : x.time.earlier h.m.date ≠ true := by
      simp only [Ne,Moment.before_iff] at after ⊢; omega
    exact if_neg no
  have paid : ¬k.PaidBefore x :=
    k.noEarlier x (List.mem_filter.mpr ⟨Joint.append.mpr (Or.inr (List.Mem.head _)),after⟩)
  have no (a : Case) (y) (i : y ∈ k.right) : ¬ Performed a x k.t y := by
    rintro ⟨u,_,_,_,_,d,q,_⟩
    rcases Joint.append.mp (show y ∈ h.xs ++ [x] from (List.mem_filter.mp i).1) with j|j
    · have b := (g .entries y j).2.2.1
      rw [Moment.through_iff] at b u
      rw [Moment.before_iff] at later
      omega
    · have eq : y = x := by simpa using j
      rw [eq,w] at q; contradiction
  have unpaid : ¬k.PaidAfter x := by
    rintro ⟨y,i,c|⟨_,c⟩⟩ <;> exact no _ y i c
  have bal := (k.balance_iff x (some (owes h.now x.what.act))).mpr (.inr ⟨unpaid,rfl⟩)
  have eligible : k.candidate x = true ↔ Oral h x toId both := by
    have fromTime : h.now.fromTime.through x.time = true := by
      have past : h.m.date.through x.time = true := by
        rw [Moment.before_iff] at after; rw [Moment.through_iff]; omega
      exact Moment.inclusive (g .period).1 past
    have old : ¬k.ProtectedOld x := by
      rintro ⟨⟨_,_,_,_,q,_⟩,_⟩; rw [w] at q; contradiction
    rw [k.candidate_iff,History.Eligible,or_iff_left (fun c => old c.1)]
    change Effective h.v h.now x.time x ↔ _
    have self : x.time.through x.time = true := by simp [Moment.through]
    simp only [Effective,Expressed,w,fromTime,self,show Admissible h.now from g .successor,
      true_and,Oral]
    rfl
  rw [run_iff]
  apply and_congr_right
  intro ok
  rw [←finding_iff k o z ok,Both.finding,stepPick h o x g later,(Both.vacant ..).mpr v]
  change (match (if k.candidate x then some x else none) with
    | none => Finding.openChoice (power h.v h.now x.time)
    | some y => if k.xs.any (satisfies k.old y k.m.date) then .satisfiedBefore y (Both.who k o y)
      else .bound y (Both.who k o y) (k.start y) (k.balance y)) = z ↔ _
  have pre := Bool.eq_false_iff.mpr (mt (k.before_iff x).mp paid)
  rw [←eligible]
  cases e : k.candidate x <;> simp [-List.any_eq_true,e,pre,who,start,bal,eq_comm]



theorem excluded_iff (o a) : inspect h o a = none ↔
    (∃ i, ¬Valid h i) ∨
    (Ready h ∧ ((Both.Free h o ∧ a ∉ h.old.acts) ∨
      ∃ x, Both.Fixed h o x ∧ (x.what.act ≠ a ∨ h.PaidBefore x ∨ h.PaidAfter x))) := by
  have bad : (∃ i, ¬Valid h i) ↔ ¬ Ready h := by simp [Ready]
  rw [bad]
  by_cases g : Ready h
  · have allowed : choice h.now 1 [a] = true ↔ a ∈ h.old.acts :=
      (one ..).trans (and_iff_right (g .successor))
    simp only [g,not_true_eq_false,false_or,true_and,←Both.vacant,←picked h o _ (g .order),
      inspect,run,(clear_iff h).mpr g,if_true,Option.bind_eq_bind,Option.bind,Both.finding]
    cases Both.pick h o with
    | none => simp [active,allowed]
    | some x =>
      simp only [Option.some.injEq,exists_eq_left',Option.some_ne_none,false_and,false_or,
        ←h.before_iff,←h.after_iff,History.balance]
      cases h.xs.any (satisfies h.old x h.m.date) <;>
        cases h.right.any (h.settles x) <;> simp [active]
  · simp [g,inspect,run,clear_iff]



theorem together_iff (o a b z w r s) (ne : a ≠ b) :
    (inspect h o a = some (z,r) ∧ inspect h o b = some (w,s)) ↔
    Ready h ∧ Both.Free h o ∧ a ∈ h.old.acts ∧ b ∈ h.old.acts ∧
    r = parcel h a ∧ s = parcel h b ∧
    ∃ p, Authority h.v h.now h.t p ∧ z = .openChoice p ∧ w = .openChoice p := by
  constructor
  · rintro ⟨left,right⟩
    obtain ⟨m,v,_⟩ := (inspect_iff ..).mp left
    obtain ⟨n,u,_⟩ := (inspect_iff ..).mp right
    have same := unique h o z w m n
    subst w
    cases z with
    | openChoice p =>
      obtain ⟨g,q,k,i,e⟩ := (open_iff ..).mp left
      obtain ⟨_,_,_,j,f⟩ := (open_iff ..).mp right
      exact ⟨g,q,i,j,e,f,p,k,rfl,rfl⟩
    | satisfiedBefore _ _ => simp [active] at v
    | bound x p t pay =>
      cases pay with
      | none => simp [active] at v
      | some _ =>
        simp only [active,beq_iff_eq] at v u
        exact False.elim (ne (v.symm.trans u))
  · rintro ⟨g,q,i,j,e,f,p,k,rfl,rfl⟩
    exact ⟨(open_iff ..).mpr ⟨g,q,k,i,e⟩,(open_iff ..).mpr ⟨g,q,k,j,f⟩⟩

end Dogma.UnlikeChoice
