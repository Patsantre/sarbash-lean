import Dogma.HeirPortionBook
set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion
open Promise
open History (Line Amounts)


def opening (h : History.Input) : History.Input :=
  {h with cover := {h.cover with spent := 0}, book := [], entries := []}

def Initial (h : History.Input) :=
  History.Linked h ∧ h.start.through h.cut = true ∧
  h.notice.event.happened.through h.start = true ∧
  History.fromDebtor h ≤ h.main.source.debt.units ∧ h.cover.guaranty.route = .solidary ∧
  Death.state h.main.source h.notice h.cut = .established .estate ∧
  Receipts.History h.main.source h.currency h.cut (History.earlier h) ∧
  ∀ p ∈ History.earlier h, p.time.earlier h.notice.event.happened = true

theorem initial_iff (h) : History.qualified (opening h) = true ↔ Initial h := by
  have clean : History.Books (opening h) ↔ h.start.through h.cut = true ∧
      h.notice.event.happened.through h.start = true ∧
      History.fromDebtor h ≤ h.main.source.debt.units := by
    constructor
    · rintro ⟨a,b,_,_,_,_,_,v,_⟩
      exact ⟨a,b,v⟩
    rintro ⟨a,b,v⟩
    exact ⟨a,b,rfl,.nil,by simp [History.cash,opening],.nil _,rfl,v,fun _ _ => Nat.zero_le _⟩
  rw [History.qualified_iff,History.Current,clean]
  simp only [Initial,and_assoc]
  rfl

def charged (a : Input) (u : Amounts) :=
  if a.separate.isSome then u.here else u.used

def spending (c : Cover) (n : Nat) :=
  c.spent == n && c.guaranty.totalPaymentLimit.all (fun l => decide (c.spent ≤ l))

def Spending (c : Cover) (n : Nat) :=
  c.spent = n ∧ ∀ l, c.guaranty.totalPaymentLimit = some l → c.spent ≤ l

theorem spending_iff (c n) : spending c n = true ↔ Spending c n := by
  cases s : c.guaranty.totalPaymentLimit <;> simp [Spending,spending,s,Option.all]

def specific (i : Instrument) (k : Key) :=
  match i.scope with
  | .specified v => v == k
  | _ => false

theorem specific_iff (i k) : specific i k = true ↔ i.scope = .specified k := by
  cases s : i.scope <;> simp [specific,s]



def instruments (a : Input) (b : Line) :=
  let i := a.h.cover.guaranty
  let x := a.h.main.source.debt.key
  let y := b.source.debt.key
  y != x && i.id != y &&
  match a.separate with
  | none => (History.select a.h y).isSome
  | some c =>
    let j := c.guaranty
    specific i x && specific j y && j.id != x && j.id != i.id &&
    j.surety == i.surety && j.debtor == i.debtor && j.creditor == i.creditor &&
    spending c (History.prior a.h).other

def Instruments (a : Input) (b : Line) :=
  let i := a.h.cover.guaranty
  let x := a.h.main.source.debt.key
  let y := b.source.debt.key
  y ≠ x ∧ i.id ≠ y ∧
  match a.separate with
  | none => History.select a.h y = some b
  | some c =>
    let j := c.guaranty
    i.scope = .specified x ∧ j.scope = .specified y ∧ j.id ≠ x ∧ j.id ≠ i.id ∧
    j.surety = i.surety ∧ j.debtor = i.debtor ∧ j.creditor = i.creditor ∧
    Spending c (History.prior a.h).other

theorem instruments_iff (a b) (second : a.h.second = some b) :
    instruments a b = true ↔ Instruments a b := by
  cases s : a.separate with
  | some c => simp [instruments,Instruments,s,spending_iff,specific_iff,and_assoc]
  | none =>
    by_cases e : b.source.debt.key = a.h.main.source.debt.key
    · simp [instruments,Instruments,e]
    simp [instruments,Instruments,s,Option.isSome_iff_exists,History.select_iff,e,second]

def direct₂ (a : Input) := Residual.prior a.h.cut a.otherD

def companion (a : Input) :=
  match a.h.second with
  | none => a.otherD.isEmpty && a.separate.isNone
  | some b =>
    History.qualified (opening (other a b)) && instruments a b &&
    decide (paidD a b + (History.prior a.h).other ≤ b.source.debt.units) &&
    EventKeys.disjoint (direct₂ a) (History.earlier a.h) &&
    EventKeys.disjoint (direct₂ a) (History.cash a.h)

def Companion (a : Input) :=
  match a.h.second with
  | none => a.otherD = [] ∧ a.separate = none
  | some b =>
    Initial (other a b) ∧ Instruments a b ∧
    paidD a b + (History.prior a.h).other ≤ b.source.debt.units ∧
    (∀ d ∈ direct₂ a, ∀ e ∈ History.earlier a.h, d.uid ≠ e.uid) ∧
    ∀ d ∈ direct₂ a, ∀ e ∈ History.cash a.h, d.uid ≠ e.uid

theorem companion_iff (a) : companion a = true ↔ Companion a := by
  cases s : a.h.second with
  | none => cases v : a.separate <;> cases w : a.otherD <;> simp [companion,Companion,s,v,w,List.isEmpty]
  | some b =>
    simp only [companion,Companion,s,Bool.and_eq_true,initial_iff,instruments_iff _ _ s,
      decide_eq_true_eq,EventKeys.disjoint_iff,and_assoc]

def check (a : Input) :=
  let h := a.h
  History.qualified (opening h) && companion a &&
  Trace.ordered (History.cash h) && EventKeys.disjoint (History.earlier h) (History.cash h) &&
  rebuild a ⟨0,0⟩ h.book == some h.entries &&
  decide (History.fromDebtor h + (History.prior h).here ≤ h.main.source.debt.units) &&
  spending h.cover (charged a (History.prior h))

structure Current (a : Input) : Prop where
  initial : Initial a.h
  second : Companion a
  ordered : Trace.Admissible (History.cash a.h)
  distinct : ∀ d ∈ History.earlier a.h, ∀ e ∈ History.cash a.h, d.uid ≠ e.uid
  records : a.h.entries.map History.original = a.h.book
  payments : Verified a
  funded : History.fromDebtor a.h + (History.prior a.h).here ≤ a.h.main.source.debt.units
  spent : Spending a.h.cover (charged a (History.prior a.h))

theorem check_iff (a) : check a = true ↔ Current a := by
  simp only [check,Bool.and_eq_true,initial_iff,companion_iff,Trace.ordered_iff,
    EventKeys.disjoint_iff,beq_iff_eq,verified_iff,decide_eq_true_eq,spending_iff,and_assoc]
  exact ⟨fun ⟨i,s,t,d,r,p,f,c⟩ => ⟨i,s,t,d,r,p,f,c⟩,
    fun k => ⟨k.initial,k.second,k.ordered,k.distinct,k.records,k.payments,k.funded,k.spent⟩⟩



theorem destinations (a j) (ok : Current a) (mem : j ∈ a.h.entries) :
    History.original j ∈ a.h.book ∧
    (j.delivery.what.forKey = a.h.main.source.debt.key ∨
      ∃ b, a.h.second = some b ∧ j.delivery.what.forKey = b.source.debt.key) := by
  refine ⟨by rw [← ok.records]; exact List.mem_map_of_mem _ mem,?_⟩
  have cut (ys : List Cession.Receipt) (m : j ∈ ys) : ∃ l r, ys = l ++ j :: r := by
    induction ys with
    | nil => cases m
    | cons x xs ih =>
      rcases List.mem_cons.mp m with rfl | later
      · exact ⟨[],xs,rfl⟩
      obtain ⟨l,r,e⟩ := ih later
      exact ⟨x :: l,r,by rw [e]; rfl⟩
  obtain ⟨l,r,e⟩ := cut _ mem
  obtain ⟨_,b,_,sel,_⟩ := ok.payments l j r e
  rcases (locate_iff ..).mp sel with x | y
  · exact Or.inl x.1
  exact Or.inr ⟨b,y.2.1,y.2.2.1.symm⟩

theorem secondTotal (a b) (ok : Current a) (line : a.h.second = some b) :
    (History.prior a.h).other = Portfolio.total
      ((a.h.entries.filter (fun j => j.delivery.what.forKey == b.source.debt.key)).map
        Cession.Receipt.attributed) := by
  have comp := ok.second
  rw [Companion,line] at comp
  have diff : b.source.debt.key ≠ a.h.main.source.debt.key := comp.2.1.1
  have exactKeys (js : List Cession.Receipt) (sub : ∀ j ∈ js, j ∈ a.h.entries) :
      js.filter (fun j => j.delivery.what.forKey != a.h.main.source.debt.key) =
      js.filter (fun j => j.delivery.what.forKey == b.source.debt.key) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      have tail := ih (fun i m => sub i (List.mem_cons_of_mem _ m))
      rw [List.filter,List.filter,tail]
      rcases (destinations _ _ ok (sub j (List.mem_cons_self ..))).2 with h | ⟨v,g,h⟩
      · have ne : (a.h.main.source.debt.key == b.source.debt.key) = false := by simp [Ne.symm diff]
        simp [h,ne]
      cases Option.some.inj (g.symm.trans line)
      simp [h,(bne_iff_ne ..).mpr diff]
  rw [(History.projections a.h).2,exactKeys _ (fun _ m => m)]

def legacy (h : History.Input) : Input := ⟨h,[],none⟩

theorem oldCurrent (h) : Current (legacy h) ↔ History.Current h ∧ Companion (legacy h) := by
  have eq : Verified (legacy h) ↔ History.Chain h ⟨0,0⟩ h.entries := by
    rw [← oldSteps]
    simp only [AllSteps,posting_iff]
    rfl
  constructor
  · intro k
    obtain ⟨link,start,death,_,route,state,hist,early⟩ := k.initial
    exact ⟨⟨link,⟨start,death,k.records,k.ordered,k.distinct,eq.mp k.payments,k.spent.1,
      k.funded,k.spent.2⟩,route,state,hist,early⟩,k.second⟩
  rintro ⟨⟨link,⟨start,death,r,t,d,p,c,f,l⟩,route,state,hist,early⟩,s⟩
  exact ⟨⟨link,start,death,Nat.le_trans (Nat.le_add_right ..) f,route,state,hist,early⟩,s,t,d,r,eq.mpr p,f,c,l⟩

def ask (a : Input) :=
  if check a then recover a.h.cover (History.net a.h) a.h.cut else none

theorem ask_iff (a r) : ask a = some r ↔
    Current a ∧ Within a.h.cover (History.net a.h) a.h.cut ∧
    0 < History.maximum a.h ∧ r = History.Writ a.h (History.maximum a.h) := by
  cases c : check a <;> simp [ask,c,← check_iff,recover_iff]
  intro _; rfl

def fresh (a : Input) (t : Moment) (e : Item Delivery) :=
  Residual.prior t a.otherD == direct₂ a && EventKeys.disjoint (direct₂ a) [e]

def Fresh (a : Input) (t : Moment) (e : Item Delivery) :=
  Residual.prior t a.otherD = direct₂ a ∧ ∀ d ∈ direct₂ a, d.uid ≠ e.uid

theorem fresh_iff (a t e) : fresh a t e = true ↔ Fresh a t e := by
  simp [fresh,Fresh,EventKeys.disjoint_iff]

def move (a : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  if check a && fresh a t e && History.clear a.h p t k e then
    Single.process a.h.cover (History.net a.h) a.h.main.terms a.h.cut t e
  else none

theorem single_iff (a p t k e w z) : move a p t k e = some (w,z) ↔
    Current a ∧ Fresh a t e ∧ History.Clear a.h p t k e ∧
    Single.process a.h.cover (History.net a.h) a.h.main.terms a.h.cut t e = some (w,z) := by
  cases m : check a <;> cases n : fresh a t e <;> cases r : History.clear a.h p t k e <;>
    simp [move,← check_iff,← fresh_iff,← History.clear_iff,m,n,r]


def Ready (a : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  let h := a.h
  Current a ∧ Fresh a t e ∧ History.Clear h p t k e ∧
  Within h.cover (History.net h) h.cut ∧ 0 < History.maximum h ∧
  History.Proper h.cover (History.net h) h.main.terms h.cut t e
    (History.Writ h (History.maximum h))

theorem move_iff (a p t k e w z) : move a p t k e = some (w,z) ↔
    Ready a p t k e ∧
    History.figures (History.net a.h) a.h.main.terms e
      (History.Writ a.h (History.maximum a.h)) = (w,z) := by
  rw [single_iff,History.document_iff]
  constructor
  · rintro ⟨c,f,b,r,q,v,g⟩
    obtain ⟨i,m,rfl⟩ := (recover_iff ..).mp q
    exact ⟨⟨c,f,b,i,m,v⟩,g⟩
  rintro ⟨⟨c,f,b,i,m,v⟩,g⟩
  exact ⟨c,f,b,_,(recover_iff ..).mpr ⟨i,m,rfl⟩,v,g⟩



def assess (a : Input) (p : Mortal.Profile) (f : Option File)
    (t : Moment) (k : Key) (e : Item Delivery) : History.Answer :=
  let h := a.h
  let result := move a p t k e
  ⟨History.barred h (History.target h),ask a,result,
    f.bind fun g => if g.shape = p then
      if History.filed h g then result.map (fun y => History.accountOf h g e y.1 y.2)
      else none
    else none⟩

theorem plea_iff (a : Input) (q : History.Plea) :
    History.barred a.h q = true ↔ History.Linked a.h ∧ q = History.target a.h :=
  History.barred_iff ..

theorem barred_iff (a p f t k e) :
    (assess a p f t k e).barred = true ↔ History.Linked a.h := by
  simp [assess,History.barred_iff]

theorem independent (a p f g t k e) :
    let x := assess a p f t k e
    let y := assess a p g t k e
    x.barred = y.barred ∧ x.request = y.request ∧ x.title = y.title :=
  ⟨rfl,rfl,rfl⟩

theorem detail_iff (a p f t k e y) : (assess a p f t k e).detail = some y ↔
    ∃ g w z, f = some g ∧ g.shape = p ∧ History.Inventory a.h g ∧
      move a p t k e = some (w,z) ∧ History.accountOf a.h g e w z = y := by
  have inv (g w z) (ok : move a p t k e = some (w,z)) :
      History.filed a.h g = true ↔ History.Inventory a.h g :=
    History.filed_iff (opening a.h) g ((History.qualified_iff _).mp
      ((initial_iff _).mpr ((single_iff ..).mp ok).1.initial))
  constructor
  · intro ok
    cases f with
    | none => cases ok
    | some g =>
      change (if g.shape = p then
        if History.filed a.h g then (move a p t k e).map
          (fun q => History.accountOf a.h g e q.1 q.2) else none else none) = some y at ok
      split at ok
      · rename_i eq
        split at ok
        · rename_i file
          obtain ⟨⟨w,z⟩,r,s⟩ := Option.map_eq_some'.mp ok
          exact ⟨g,w,z,rfl,eq,(inv _ _ _ r).mp file,r,s⟩
        cases ok
      cases ok
  rintro ⟨g,w,z,rfl,rfl,v,r,rfl⟩
  simp [assess,(inv _ _ _ r).mpr v,r]



theorem compatible (h p f t k e) (extra : Companion (legacy h)) :
    assess (legacy h) p f t k e = History.assess h p f t k e := by
  have c : check (legacy h) = History.qualified h := by
    apply Bool.eq_iff_iff.mpr
    rw [check_iff,oldCurrent,History.qualified_iff,and_iff_left extra]
  have req : ask (legacy h) = History.ask h := by rw [ask,c]; rfl
  have step : move (legacy h) p t k e = History.move h p t k e := by
    have d : fresh (legacy h) t e = true := rfl
    rw [move,c,d,Bool.and_true]; rfl
  simp only [assess,req,step,History.assess,History.account,History.payment]
  simp only [legacy]
  cases f with
  | none => rfl
  | some g => by_cases q : g.shape = p <;> cases v : History.filed h g <;> simp [v,q]

theorem oneDebt (h p f t k e) (only : h.second = none) :
    assess (legacy h) p f t k e = History.assess h p f t k e := by
  apply compatible
  simp [Companion,legacy,only]

end Dogma.Personal.Transfer.Heirs.HeirPortion
