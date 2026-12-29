import Dogma.HeirPortion


set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion
open Promise
open History (Line Amounts)

def used (a : Input) := charged a (History.prior a.h)
def due (a : Input) := (History.net a.h).due
def ceiling (a : Input) := a.h.cover.guaranty.totalPaymentLimit

theorem settled (a) (ok : Current a) :
    Received a.h.main.source.debt a.h.cut (History.earlier a.h) (History.fromDebtor a.h) ∧
    History.fromDebtor a.h + (History.prior a.h).here + due a = a.h.main.source.debt.units ∧
    a.h.cover.spent = used a ∧ (∀ l, ceiling a = some l → used a ≤ l) := by
  have s : a.h.cover.spent = used a := ok.spent.1
  have v := ok.funded
  refine ⟨(received_iff ..).mp rfl,?_,s,?_⟩
  · rw [due,History.due]; omega
  rw [← s]; exact ok.spent.2

theorem otherSettled (a b) (ok : Current a) (line : a.h.second = some b) :
    b.source.debt.key ≠ a.h.main.source.debt.key ∧
    Receipts.History b.source a.h.currency a.h.cut (direct₂ a) ∧
    Received b.source.debt a.h.cut (direct₂ a) (paidD a b) ∧
    paidD a b + (History.prior a.h).other + (balanceAt a (History.prior a.h) b).due =
      b.source.debt.units ∧
    (∀ c, a.separate = some c → Spending c (History.prior a.h).other) := by
  have comp := ok.second
  rw [Companion,line] at comp
  obtain ⟨init,inst,bound,_⟩ := comp
  obtain ⟨ne,_,i⟩ := inst
  obtain ⟨_,_,_,_,_,_,r,_⟩ := init
  refine ⟨ne,r,(received_iff ..).mp rfl,?_,?_⟩
  · rw [due_second _ _ _ ne]; omega
  intro c hc
  rw [hc] at i
  exact i.2.2.2.2.2.2.2

theorem shared (a) (ok : Current a) (one : a.separate = none) :
    used a = (History.prior a.h).here + (History.prior a.h).other ∧
    a.h.cover.spent = Portfolio.total (a.h.entries.map Cession.Receipt.attributed) := by
  rw [(settled a ok).2.2.1,← History.totalBooked a.h.main.source.debt.key]
  simp [used,charged,one,History.prior,History.Amounts.used]

theorem own (a c) (ok : Current a) (two : a.separate = some c) :
    used a = (History.prior a.h).here ∧ c.spent = (History.prior a.h).other := by
  refine ⟨by simp [used,charged,two],?_⟩
  cases l : a.h.second with
  | some b => exact ((otherSettled _ _ ok l).2.2.2.2 c two).1
  | none =>
    have comp := ok.second
    simp [Companion,l,two] at comp

theorem ownLimit (a l) (ok : Current a) (cap : ceiling a = some l) :
    History.maximum a.h = min (due a) (l - used a) := by
  rw [History.ownLimit _ _ cap,due,History.due,(settled _ ok).2.2.1]

theorem separateLimit (a c l) (ok : Current a) (two : a.separate = some c)
    (cap : ceiling a = some l) :
    History.maximum a.h = min (due a) (l - (History.prior a.h).here) ∧
    (∀ j, c.guaranty.totalPaymentLimit = some j → (History.prior a.h).other ≤ j) := by
  obtain ⟨s,d⟩ := own _ _ ok two
  refine ⟨by rw [ownLimit _ _ ok cap,s],?_⟩
  have comp := ok.second
  cases line : a.h.second with
  | none => simp [Companion,line,two] at comp
  | some b =>
    have bound := (otherSettled _ _ ok line).2.2.2.2 _ two
    rw [← d]; exact bound.2

theorem unlimited (a) (cap : ceiling a = none) :
    History.maximum a.h = due a := by rw [History.unlimited _ cap,due,History.due]

def Fits (a : Input) (q : Nat) :=
  History.fromDebtor a.h + (History.prior a.h).here + q ≤ a.h.main.source.debt.units ∧
  ∀ l, ceiling a = some l → used a + q ≤ l

theorem fits_iff (a q) (ok : Current a) : q ≤ History.maximum a.h ↔ Fits a q := by
  obtain ⟨_,eq,_,room⟩ := settled a ok
  cases cap : ceiling a with
  | none => simp [Fits,cap,unlimited _ cap]; omega
  | some l =>
    have s := room l cap
    simp [Fits,cap,ownLimit _ _ ok cap]
    omega

theorem demand_iff (a r) : ask a = some r ↔
    Current a ∧ Within a.h.cover (History.net a.h) a.h.cut ∧
    r = History.Writ a.h r.qty ∧ 0 < r.qty ∧ Fits a r.qty ∧ ¬ Fits a (r.qty+1) := by
  rw [ask_iff]
  constructor
  · rintro ⟨c,v,p,rfl⟩
    exact ⟨c,v,rfl,p,(fits_iff _ _ c).mp (Nat.le_refl _),
      fun bad => Nat.not_succ_le_self _ ((fits_iff _ _ c).mpr bad)⟩
  rintro ⟨c,v,id,p,f,g⟩
  rw [← fits_iff _ _ c] at f g
  have s : r.qty = History.maximum a.h := by omega
  exact ⟨c,v,by omega,id.trans (congrArg (History.Writ a.h) s)⟩

theorem noClaim_iff (a) (c : Current a)
    (v : Within a.h.cover (History.net a.h) a.h.cut) :
    ask a = none ↔ due a = 0 ∨ ceiling a = some (used a) := by
  have empty : ask a = none ↔ History.maximum a.h = 0 := by
    cases eq : ask a with
    | some r =>
      have pos := ((ask_iff ..).mp eq).2.2.1
      simp [Nat.ne_of_gt pos]
    | none =>
      by_cases m : 0 < History.maximum a.h
      · have yes := (ask_iff a _).mpr ⟨c,v,m,rfl⟩
        rw [eq] at yes
        cases yes
      simp [Nat.eq_zero_of_not_pos m]
  rw [empty]
  cases cap : ceiling a with
  | none => simp [unlimited _ cap]
  | some l =>
    have b := (settled _ c).2.2.2 l cap
    simp [ownLimit _ _ c cap]
    omega

theorem identifies (a p t k e w z) (ok : move a p t k e = some (w,z)) :
    let h := a.h
    k = h.main.source.debt.key ∧ e.what.forKey = h.cover.guaranty.id ∧ e.what.forKey ≠ k ∧
    e.deal = h.main.source.debt.deal ∧ e.what.giver = h.cover.guaranty.surety ∧
    e.what.recipient = h.main.source.debt.creditor ∧ e.what.object = .money h.currency ∧
    h.cut.earlier e.time = true ∧ e.time.through t = true ∧
    z.successor = {h.main.source.debt with
      creditor := h.cover.guaranty.surety, units := z.successor.units} ∧ z.terms = h.main.terms ∧ z.date = e.time ∧
    Law (Single.fund h.cover (History.net h) h.main.terms e w) t := by
  obtain ⟨_,_,⟨_,_,_,rfl,_⟩,proc⟩ := (single_iff ..).mp ok
  obtain ⟨id,diff,payer,payee,_⟩ := Single.credited _ _ _ _ _ _ _ _ proc
  obtain ⟨bond,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ proc
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp proc).2.2)).1
  obtain ⟨_,_,_,_,_,ord,_,_,_,doc⟩ := ((move_iff ..).mp ok).1
  simp only [Routes.Tape.valid,Routes.Tape.addressed,Single.post,Bond.direct,
    Bool.and_eq_true,beq_iff_eq,and_assoc] at doc
  obtain ⟨deal,after,_,_,_,_,_,_,unit,_⟩ := doc
  exact ⟨rfl,id,diff,deal,payer,payee,unit,after,((Bool.and_eq_true ..).mp ord).1,
    bond,terms,date,law⟩

theorem conserved (a p t k e w z) (ok : move a p t k e = some (w,z)) :
    let q := z.successor.units
    0 < q ∧ q = min (History.maximum a.h) e.what.units ∧
    History.fromDebtor a.h + (History.prior a.h).here + q + z.held = a.h.main.source.debt.units ∧
    (∀ l, ceiling a = some l → used a + q ≤ l) ∧
    q + w.excessP = e.what.units ∧ w.debt.free + q = History.maximum a.h ∧
    w.debt.face = z.held ∧ w.excessD = 0 := by
  obtain ⟨c,_,_,proc⟩ := (single_iff ..).mp ok
  obtain ⟨_,_,_,_,zero,ex,face,rest,free⟩ := Single.credited _ _ _ _ _ _ _ _ proc
  have old := (settled _ c).2.1
  have bound : z.successor.units ≤ History.maximum a.h := by
    rw [History.maximum,← free]; exact Nat.le_add_left ..
  have result := (Transfer.together ..).mpr ((Single.trace ..).mp proc).2.2
  have sz := (extent _ _ _ result).2.2.2.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,pos,_⟩,_⟩ := ((title ..).mp result).1
  unfold due at old
  exact ⟨sz ▸ pos,Single.proceeds _ _ _ _ _ _ _ _ proc,by omega,
    ((fits_iff _ _ c).mp bound).2,ex,free,face.symm,zero⟩



def Portion (a : Input) (cash q left extra : Nat) :=
  History.fromDebtor a.h + (History.prior a.h).here + q + left = a.h.main.source.debt.units ∧
  q + extra = cash ∧ (∀ l, ceiling a = some l → used a + q ≤ l) ∧
  (left = 0 ∨ extra = 0 ∨ ceiling a = some (used a + q))

theorem portion_iff (a cash q left extra) (c : Current a) :
    Portion a cash q left extra ↔
      q = min (History.maximum a.h) cash ∧ q + left = due a ∧ q + extra = cash := by
  obtain ⟨_,eq,_,room⟩ := settled a c
  cases cap : ceiling a with
  | none => simp [Portion,cap,unlimited _ cap]; omega
  | some l =>
    have bound := room l cap
    simp [Portion,cap,ownLimit _ _ c cap]
    omega

theorem credited_iff (a p t k e q left extra) :
    (∃ w z, move a p t k e = some (w,z) ∧
      z.successor.units = q ∧ z.held = left ∧ w.excessP = extra) ↔
    Ready a p t k e ∧ Portion a e.what.units q left extra := by
  constructor
  · rintro ⟨w,z,run,rfl,rfl,rfl⟩
    have ready := ((move_iff ..).mp run).1
    obtain ⟨_,m,eq,_,ex,_⟩ := conserved _ _ _ _ _ _ _ run
    have d := (settled _ ready.1).2.1
    exact ⟨ready,(portion_iff _ _ _ _ _ ready.1).mpr ⟨m,by omega,ex⟩⟩
  rintro ⟨ready,nums⟩
  obtain ⟨m,b,d⟩ := (portion_iff _ _ _ _ _ ready.1).mp nums
  refine ⟨_,_,(move_iff ..).mpr ⟨ready,rfl⟩,m.symm,?_,?_⟩
  · change due a - min (History.maximum a.h) e.what.units = left
    omega
  change e.what.units - min (History.maximum a.h) e.what.units = extra
  omega




structure Ends where
  debt : Bool
  payment : Bool
  limit : Bool
  deriving DecidableEq, Repr

def ends (a : Input) (w : Routes.Tape.Balance) (z : Transfer.Result) : Ends :=
  ⟨z.held == 0,w.excessP == 0,ceiling a == some (used a + z.successor.units)⟩

theorem intersections (a p t k e w z) (ok : move a p t k e = some (w,z)) :
    let r := due a
    let n := e.what.units
    let f := ends a w z
    (f.debt = true ↔ r ≤ n ∧ ∀ l, ceiling a = some l → used a + r ≤ l) ∧
    (f.payment = true ↔ n ≤ r ∧ ∀ l, ceiling a = some l → used a + n ≤ l) ∧
    (f.limit = true ↔ ∃ l, ceiling a = some l ∧ l ≤ used a + r ∧ l ≤ used a + n) ∧
    (w.debt.free = 0 ↔ f.debt = true ∨ f.limit = true) ∧
    (f.debt = true ∨ f.payment = true ∨ f.limit = true) := by
  have c := ((single_iff ..).mp ok).1
  obtain ⟨_,m,b,_,ex,free,_⟩ := conserved _ _ _ _ _ _ _ ok
  obtain ⟨_,eq,_,room⟩ := settled _ c
  cases cap : ceiling a with
  | none =>
    rw [unlimited _ cap] at m free
    simp [ends,cap] <;> repeat' apply And.intro
    all_goals omega
  | some l =>
    have bound := room l cap
    rw [ownLimit _ _ c cap] at m free
    simp [ends,cap] <;> repeat' apply And.intro
    all_goals omega



def Answers (a : Input) (p : Mortal.Profile) (f : Option File)
    (t : Moment) (k : Key) (e : Item Delivery) (y : History.Answer) :=
  let h := a.h
  let effect := fun w z => Ready a p t k e ∧
    History.figures (History.net h) h.main.terms e
      (History.Writ h (History.maximum h)) = (w,z)
  (y.barred = true ↔ History.Linked h) ∧
  (∀ r, y.request = some r ↔ Current a ∧ Within h.cover (History.net h) h.cut ∧
    r = History.Writ h r.qty ∧ 0 < r.qty ∧ Fits a r.qty ∧ ¬ Fits a (r.qty+1)) ∧
  (∀ w z, y.title = some (w,z) ↔ effect w z) ∧
  ∀ d, y.detail = some d ↔ ∃ g w z, f = some g ∧ g.shape = p ∧ History.Inventory h g ∧
    effect w z ∧ History.accountOf h g e w z = d

private theorem sameOption {α : Type} (x y : Option α)
    (v : ∀ z, y = some z ↔ x = some z) : x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some b => exact (v b).mp rfl
  | some b => exact ((v b).mpr rfl).symm

theorem assess_iff (a p f t k e y) :
    assess a p f t k e = y ↔ Answers a p f t k e y := by
  have ok : Answers a p f t k e (assess a p f t k e) := by
    refine ⟨barred_iff ..,fun r => demand_iff ..,fun w z => move_iff ..,?_⟩
    intro d
    simp only [detail_iff,move_iff]
  constructor
  · rintro rfl; exact ok
  intro h
  have b := Bool.eq_iff_iff.mpr (ok.1.trans h.1.symm)
  have r := sameOption _ _ (fun v => (h.2.1 v).trans (ok.2.1 v).symm)
  have m := sameOption _ _ (fun (w,z) => (h.2.2.1 w z).trans (ok.2.2.1 w z).symm)
  have d := sameOption _ _ (fun v => (h.2.2.2 v).trans (ok.2.2.2 v).symm)
  have ext (x y : History.Answer) (b : x.barred = y.barred) (r : x.request = y.request)
      (m : x.title = y.title) (d : x.detail = y.detail) : x = y := by
    cases x; cases y
    rw [History.Answer.mk.injEq]
    exact ⟨b,r,m,d⟩
  exact ext _ _ b r m d



theorem estateView (a p g t k e d)
    (ok : (assess a p (some g) t k e).detail = some d) :
    let h := a.h
    History.Inventory h g ∧ move a p t k e = some (d.balance,d.transfer) ∧
    d.rightOfSurety = (History.prior h).here + d.transfer.successor.units ∧
    d.direct + d.transfer.held + d.rightOfSurety = h.main.source.debt.units ∧
    d.available = estate g ∧ d.leastLoss = d.rightOfSurety - estate g ∧
    (∀ x y, History.Possible h d.transfer g x y ↔
      x ≤ d.transfer.held ∧ y ≤ d.rightOfSurety ∧ x+y ≤ estate g) ∧
    ∀ r ∈ g.rows,
      let m := Residual.record (History.before h) h.cut g h.direct
      Mortal.acquire m r.grant h.cut h.cut true = some (Residual.came (History.before h) r) ∧
      (against d.transfer r).creditor = h.cover.guaranty.surety ∧
      (against d.transfer r).debtor = r.grant.heir ∧
      Mortal.limit m r.grant (against d.transfer r) =
        min d.transfer.successor.units (usable r) := by
  obtain ⟨f,w,z,name,_,inv,run,rfl⟩ := (detail_iff ..).mp ok
  cases name
  have c := ((single_iff ..).mp run).1
  have filed : History.filed a.h g = true :=
    (History.filed_iff (opening a.h) g ((History.qualified_iff _).mp
      ((initial_iff _).mpr c.initial))).mpr inv
  have listed := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp filed).1).2
  have sz := (conserved _ _ _ _ _ _ _ run).2.2.1
  refine ⟨inv,run,rfl,?_,rfl,rfl,History.possible_iff _ _ _,?_⟩
  · change History.fromDebtor a.h + z.held + ((History.prior a.h).here + z.successor.units) = _
    omega
  intro r mr
  have take := ((Residual.each _ _ _ _ _ listed).2.2 r mr).2.1
  have id := Single.identity _ _ _ _ _ _ _ _ ((single_iff ..).mp run).2.2.2
  exact ⟨take,congrArg Bond.creditor id.1,rfl,rfl⟩




def JointRoom (a : Input) (b : Line) (z : Transfer.Result) (g : File) (x y u v : Nat) :=
  x ≤ z.held ∧ y ≤ History.acquired a.h z ∧
  u ≤ (balanceAt a (History.prior a.h) b).due ∧ v ≤ (History.prior a.h).other ∧
  ∃ xs, Portfolio.within xs (limits g) = true ∧ Portfolio.total xs = x+y+u+v

theorem joint_iff (a b z g x y u v) : JointRoom a b z g x y u v ↔
    x ≤ z.held ∧ y ≤ History.acquired a.h z ∧
    u ≤ (balanceAt a (History.prior a.h) b).due ∧ v ≤ (History.prior a.h).other ∧
    x+y+u+v ≤ estate g := by
  constructor
  · rintro ⟨i,j,m,n,xs,w,e⟩
    exact ⟨i,j,m,n,e ▸ Portfolio.ceiling _ _ ((Portfolio.parts ..).mp w)⟩
  rintro ⟨i,j,m,n,le⟩
  obtain ⟨fit,eq⟩ := Portfolio.attain (x+y+u+v) (limits g)
  exact ⟨i,j,m,n,_,(Portfolio.parts ..).mpr fit,eq.trans (Nat.min_eq_left le)⟩

theorem bothInFull (a p g t k e w z b) (run : move a p t k e = some (w,z))
    (second : a.h.second = some b) :
    JointRoom a b z g z.held (History.acquired a.h z)
      (balanceAt a (History.prior a.h) b).due (History.prior a.h).other ↔
    a.h.main.source.debt.units + b.source.debt.units ≤
      History.fromDebtor a.h + paidD a b + estate g := by
  have first := (conserved _ _ _ _ _ _ _ run).2.2.1
  have next := (otherSettled _ _ ((single_iff ..).mp run).1 second).2.2.2.1
  rw [joint_iff,History.acquired]
  omega

end Dogma.Personal.Transfer.Heirs.HeirPortion
