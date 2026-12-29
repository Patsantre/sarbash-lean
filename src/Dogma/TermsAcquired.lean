import Dogma.CessionTermsStop

set_option autoImplicit false




namespace Dogma.Cession.TermsAcquired
open Mail

inductive Title where
  | assignment (give take : Bool)
  | inheritance (deceased heir : Person) (accepted : Bool)
  | decree (authority effective : Bool) (winner : Person) (right : Key)
  deriving DecidableEq, Repr

def Title.basis (m : Move) (n : Nat) : Title → Basis
  | .assignment g a => .agreement ⟨m.old,m.next,g,a,n⟩
  | .inheritance _ h a => .inheritance h a
  | .decree l o w k => .court l o w k

def Title.owner (m : Move) : Title → Bool
  | .inheritance d _ _ => d == m.old
  | _ => true

def Title.Valid (m : Move) : Title → Prop
  | .assignment g a => g = true ∧ a = true
  | .inheritance d h a => d = m.old ∧ h = m.next ∧ a = true
  | .decree l o w k => l = true ∧ o = true ∧ w = m.next ∧ k = m.key

theorem title_iff (m : Move) (g : Title) (r : Right) :
    g.owner m = true ∧ Trigger r m (g.basis m r.b.units) ↔ g.Valid m := by
  cases g <;> simp [Title.owner,Title.basis,Title.Valid,Trigger]

theorem whole (m : Move) (g : Title) (r : Right) :
    count r (g.basis m r.b.units) = r.b.units := by
  cases g <;> simp [Title.basis,count]

structure Case where
  initial : Right
  payments : List (Item Delivery)
  box : Box
  move : Move
  title : Title
  permitted : Bool
  asOf : Moment
  complete : Bool
  deriving DecidableEq, Repr

def before (ps : List (Item Delivery)) (t : Moment) : List (Item Action) :=
  (ps.filter (fun p => p.time.through t)).map fun p => ⟨p.uid,p.deal,p.time,.pay p.what⟩

def Case.cause (f : Case) (s : State) := f.title.basis f.move s.current.b.units

def Case.entry (f : Case) (s : State) : Item Action :=
  ⟨f.move.id,f.move.deal,f.move.date,.pass f.move (f.cause s) f.permitted⟩

def Case.journal (f : Case) (s : State) :=
  before f.payments f.move.date ++ [f.entry s]



def ledger (f : Case) : Option (State × State) :=
  (run f.box (beginAt f.initial) (before f.payments f.move.date)).bind fun s =>
    if f.complete && f.move.date.through f.asOf && Trace.ordered (f.journal s) &&
        onMoney f.initial.b && f.title.owner f.move
    then (Mail.transfer s f.move (f.cause s) f.permitted).map (s,·)
    else none

structure Facts (f : Case) (s : State) : Prop where
  prior : History f.box (beginAt f.initial) (before f.payments f.move.date) s
  complete : f.complete = true
  reached : f.move.date.through f.asOf = true
  ordered : Trace.Admissible (f.journal s)
  money : f.initial.b.conduct = .doAct ∧ ∃ k, f.initial.b.object = .money k
  same : Matches s.current f.move
  positive : 0 < s.current.b.units
  ordinary : s.current.char = .ordinary
  title : f.title.Valid f.move
  permit : f.permitted = true

private theorem money_iff (b : Bond) :
    onMoney b = true ↔ b.conduct = .doAct ∧ ∃ k, b.object = .money k := by
  cases e : b.object <;> simp [onMoney,e]

theorem shift_iff (f : Case) (s z : State) :
    Mail.transfer s f.move (f.cause s) f.permitted = some z ↔
    Matches s.current f.move ∧ 0 < s.current.b.units ∧ s.current.char = .ordinary ∧
    Trigger s.current f.move (f.cause s) ∧ f.permitted = true ∧
    z = TermsAt.successor s f.move := by
  rw [step_iff]
  have n : count s.current (f.cause s) = s.current.b.units := whole ..
  have t : f.move.date.through f.move.date = true := by simp [Moment.through]
  constructor
  · rintro ⟨a,⟨_,_,m,p,o,g,_,u,_,e,_⟩,_,rfl⟩
    refine ⟨m,p,o,g,u,?_⟩
    rw [e,n]
    rfl
  · rintro ⟨m,p,o,g,u,rfl⟩
    refine ⟨splitAt s.current f.move s.current.b.units,
      ⟨⟨_,rfl,t,t⟩,t,m,p,o,g,n.symm ▸ p,u,?_⟩,Nat.sub_self _,rfl⟩
    rw [n]
    exact (split_iff ..).mp rfl

theorem ledger_iff (f : Case) (s z : State) :
    ledger f = some (s,z) ↔ Facts f s ∧ z = TermsAt.successor s f.move := by
  rw [ledger,Option.bind_eq_some]
  constructor
  · rintro ⟨u,prev,v⟩
    split at v
    · rename_i good
      obtain ⟨w,j,e⟩ := Option.map_eq_some.mp v
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      simp only [Bool.and_eq_true,Trace.ordered_iff,money_iff] at good
      obtain ⟨⟨⟨⟨c,d⟩,l⟩,b⟩,a⟩ := good
      obtain ⟨m,p,o,g,k,q⟩ := (shift_iff ..).mp j
      exact ⟨⟨(run_iff ..).mp prev,c,d,l,b,m,p,o,(title_iff ..).mp ⟨a,g⟩,k⟩,q⟩
    · contradiction
  · rintro ⟨h,e⟩
    obtain ⟨a,g⟩ := (title_iff _ _ s.current).mpr h.title
    refine ⟨s,(run_iff ..).mpr h.prior,?_⟩
    rw [if_pos (by simp [h.complete,h.reached,Trace.ordered_iff,h.ordered,money_iff,h.money,a]),
      (shift_iff ..).mpr ⟨h.same,h.positive,h.ordinary,g,h.permit,e⟩]
    rfl



theorem replay {f : Case} {s z : State} (h : ledger f = some (s,z)) :
    Mail.review f.initial f.box f.move.date (f.journal s) = some z := by
  obtain ⟨g,e⟩ := (ledger_iff ..).mp h
  have cut : (f.journal s).filter (fun x => x.time.through f.move.date) = f.journal s := by
    apply TermsAt.allSeen
    intro x hx
    rcases Joint.append.mp hx with m|m
    · obtain ⟨y,q,rfl⟩ := List.mem_map.mp m
      exact (List.mem_filter.mp q).2
    · have eq : x = f.entry s := by simpa using m
      simp [eq,Case.entry,Moment.through]
  have last : Mail.next f.box s (f.entry s) = some z := by
    have k := (shift_iff ..).mpr ⟨g.same,g.positive,g.ordinary,
      ((title_iff _ _ s.current).mpr g.title).2,g.permit,e⟩
    simpa [Mail.next,Case.entry,g.same.1] using k
  rw [Mail.checked]
  dsimp only
  rw [cut]
  refine ⟨g.ordered,?_⟩
  suffices ∀ (u : State) (xs : List (Item Action)), History f.box u xs s →
      History f.box u (xs ++ [f.entry s]) z from this _ _ g.prior
  intro u xs j
  clear h g e cut
  induction j with
  | empty => exact .add _ _ _ _ _ last (.empty _)
  | add _ _ _ _ _ k _ ih => exact .add _ _ _ _ _ k (ih last)


def ofSale (f : TermsAt.File) : Case :=
  ⟨f.initial,f.payments,f.box,f.move,.assignment f.give f.accept,f.permitted,f.asOf,f.complete⟩

theorem sale_ledger (f : TermsAt.File) (m : onMoney f.initial.b = true) :
    ledger (ofSale f) = TermsAt.ledger f := by
  simp only [ledger,ofSale,m,Bool.and_true,Title.owner]
  rfl

private def rest (r : Right) (n : Nat) := {r with b := {r.b with units := n}}



private theorem priorVolume (box : Box) (ps : List (Item Delivery)) (t : Moment)
    (r : Right) (s z : State) (n : Nat)
    (first : s.first = r.b.creditor) (initial : s.history = [])
    (right : s.current = rest r n) (h : run box s (before ps t) = some z) :
    z.first = r.b.creditor ∧ z.history = [] ∧
    z.current = rest r (n - volume r.b t ps) := by
  induction ps generalizing s n with
  | nil =>
    change some s = some z at h
    cases h
    exact ⟨first,initial,right⟩
  | cons p ps ih =>
    rw [before,List.filter_cons] at h
    by_cases early : p.time.through t = true
    · rw [if_pos early,List.map_cons,run,Option.bind_eq_some] at h
      obtain ⟨u,step,tail⟩ := h
      simp only [Mail.next] at step
      split at step
      · contradiction
      split at step
      · contradiction
      cases step
      have k : discharge box s p = if r.b.direct p then min n p.what.units else 0 := by
        by_cases yes : p.what.recipient = r.b.creditor <;>
          simp [discharge,participant,addressee,first,initial,right,rest,target,Mail.last,Bond.direct,yes]
      have now : (consume box s p).current = rest r (n - discharge box s p) := by
        simp only [consume,right,rest]
      have eq : n - discharge box s p - volume r.b t ps = n - volume r.b t (p :: ps) := by
        rw [k,volume]
        cases r.b.direct p <;> simp [early] <;> omega
      rw [← eq]
      exact ih (consume box s p) _ first initial now tail
    · rw [if_neg early] at h
      simpa only [volume,early,false_and,if_false,Nat.zero_add] using ih s n first initial right h

theorem origin {f : Case} {s : State} (h : Facts f s) :
    s.first = f.initial.b.creditor ∧ s.history = [] ∧
    s.current = {f.initial with b := {f.initial.b with units :=
      (Dogma.balance f.initial.b f.move.date f.payments).openAmount}} :=
  priorVolume f.box f.payments f.move.date f.initial (beginAt f.initial) s
    f.initial.b.units rfl rfl rfl ((run_iff ..).mpr h.prior)

theorem amount_iff {f : Case} {s z : State} (h : ledger f = some (s,z)) (n : Nat) :
    z.current.b.units = n ↔ 0 < n ∧ ∃ paid,
      Received f.initial.b f.move.date f.payments paid ∧ n + paid = f.initial.b.units := by
  obtain ⟨g,rfl⟩ := (ledger_iff ..).mp h
  have p := g.positive
  change s.current.b.units = n ↔ _
  rw [(origin g).2.2] at p ⊢
  simp only [Dogma.balance,settle,← received_iff,exists_eq_left'] at p ⊢
  omega

theorem preserved {f : Case} {s z : State} (h : ledger f = some (s,z)) :
    z.first = f.move.old ∧ z.history = [f.move] ∧
    z.current = {f.initial with b := {f.initial.b with
      creditor := f.move.next
      units := (Dogma.balance f.initial.b f.move.date f.payments).openAmount}} ∧
    z.current.b.units + z.toHolder + z.toOthers = f.initial.b.units := by
  obtain ⟨g,rfl⟩ := (ledger_iff ..).mp h
  obtain ⟨a,b,c⟩ := origin g
  have m := g.same.2.2.2.1
  rw [c] at m
  have sum := (Mail.balance _ _ _ _ g.prior).1
  simp only [beginAt,assigned,Nat.add_zero] at sum
  refine ⟨a.trans m,?_,?_,sum⟩
  · change s.history ++ [f.move] = _
    rw [b]; rfl
  · rw [TermsAt.successor,c]
    rfl

private theorem lastItem (xs : List (Item Action)) (a b : Item Action)
    (uid : a.uid = b.uid) (time : a.time = b.time) :
    Trace.ordered (xs ++ [a]) = Trace.ordered (xs ++ [b]) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change ((_ : Bool) && Trace.ordered (xs ++ [a])) =
        ((_ : Bool) && Trace.ordered (xs ++ [b]))
    rw [ih]
    have eq (p : Item Action → Bool) : p a = p b →
        (xs ++ [a]).all p = (xs ++ [b]).all p := by
      intro same
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      simp [Joint.append,or_imp,forall_and,same]
    exact congrArg (fun y => y && Trace.ordered (xs ++ [b]))
      (eq (fun z => x.uid != z.uid && x.time.earlier z.time) (by simp [uid,time]))



theorem retitle_iff {f : Case} {s : State} (h : Facts f s) (k : Title) :
    Facts {f with title := k} s ↔ k.Valid f.move := by
  constructor
  · exact fun q => q.title
  · intro q
    refine ⟨h.prior,h.complete,h.reached,?_,h.money,h.same,h.positive,h.ordinary,q,h.permit⟩
    let alt : Case := {f with title := k}
    have eq : Trace.ordered (alt.journal s) = Trace.ordered (f.journal s) :=
      lastItem (before f.payments f.move.date) (alt.entry s) (f.entry s) rfl rfl
    exact (Trace.ordered_iff ..).mp (eq.trans ((Trace.ordered_iff ..).mpr h.ordered))

end Dogma.Cession.TermsAcquired
