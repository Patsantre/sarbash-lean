import Dogma.RecoverCostTitle
import Dogma.SecondaryBatchNet




set_option autoImplicit false
namespace Dogma.Secondary.RecoverCost
open Triangle Correspondence
open Correspondence.Settlement.Writ (Step receipt repaid cents Collected)

def face (q : Quote) := (q.recourse.map Title.amount).getD 0

theorem face_iff {p t q} (h : q.cost.Traced) (e : q.recourse = claim p t q.cost) :
    face q ≤ q.cost.saved ∧
    (face q = q.cost.saved ↔ Ordinary p t ∨ q.cost.saved = 0) ∧
    (0 < face q ↔ Ordinary p t ∧ q.cost.counter < q.cost.applied) := by
  have amt := (amount_eq h).1
  have pos := (Position.gap h).2.2.2.1
  unfold face
  rw [e,← ordinary,claim,amt]
  by_cases r : Warning.defaultRoute p.x.file.relation.basis = .recourse ∧ donated t = false
  · by_cases f : 0 < q.cost.saved
    · simp [r.1,r.2,f,title,pos.mp f]
    · have n := Nat.eq_zero_of_not_pos f
      simp [r.1,r.2,n,← pos]
  · have no : ¬ (Warning.defaultRoute p.x.file.relation.basis = .recourse ∧
        donated t = false ∧ 0 < q.cost.saved) := fun k => r ⟨k.1,k.2.1⟩
    rw [if_neg no]
    simp only [Option.map_none,Option.getD_none, Nat.zero_le, Nat.lt_irrefl, r, false_or, false_and]
    simp [eq_comm]

def key (e : Step) := match e.what with
  | .ask z | .pay z _ => z.paid

def part (id : Key) (xs : List Step) := xs.filter fun e => key e == id
def past (xs : List Step) (e : Step) := repaid (xs.filter fun r => r.time.earlier e.time)

def allows (p : Payment) (n : Nat) (xs : List Step) (e : Step) :=
  decide (0 < n) && receipt p n e && match e.what with
    | .ask z => decide (z.amount + past xs e ≤ n)
    | .pay _ _ => true

def Matches (p : Payment) (n : Nat) (xs : List Step) (e : Step) :=
  0 < n ∧ match e.what with
    | .ask z => z = title p z.amount ∧ 0 < z.amount ∧ z.amount + past xs e ≤ n
    | .pay z v => z = title p n ∧ v.giver = p.x.file.relation.debt.debtor ∧
        v.recipient = p.x.file.relation.additional ∧ v.forKey = p.actual.uid ∧
        v.object = p.x.file.relation.debt.object ∧ 0 < v.units

theorem allows_iff (p n xs e) : allows p n xs e = true ↔ Matches p n xs e := by
  cases k : e.what with
  | pay => simp [allows,receipt,Matches,k,and_assoc]
  | ask z =>
    simp only [allows,receipt,Matches,k,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
    exact ⟨fun ⟨⟨m,id,b,_⟩,l⟩ => ⟨m,id,b,l⟩,
      fun ⟨m,id,b,l⟩ => ⟨⟨m,id,b,by omega⟩,l⟩⟩


theorem request (i d c z xs) :
    repaid (⟨i,d,c,.ask z⟩::xs) = repaid xs := by simp [repaid,cents]

theorem remittance (i d c z v xs) :
    repaid (⟨i,d,c,.pay z v⟩::xs) = v.units + repaid xs := rfl

def reserved (d : File) :=
  oldIds d.p.x ++ newIds d.p ++ (Settlement.events d.p d.letters).map Item.uid



def register (d : File) (ids : List Key) (xs : List Step) (c : Moment) (complete : Evidence) :=
  complete == .yes && d.p.cut.through c && Trace.ordered xs &&
    xs.all (fun e => e.deal == d.p.x.file.relation.debt.deal &&
      d.p.cut.earlier e.time && e.time.through c && decide (key e ∈ ids) &&
      decide (e.uid ∉ ids ++ reserved d) && (d.p.x.file.papers e.uid).isNone)

def Recorded (d : File) (ids : List Key) (xs : List Step) (c : Moment) (complete : Evidence) :=
  complete = .yes ∧ d.p.cut.through c = true ∧ Trace.Admissible xs ∧
    ∀ e ∈ xs, e.deal = d.p.x.file.relation.debt.deal ∧
      d.p.cut.earlier e.time = true ∧ e.time.through c = true ∧ key e ∈ ids ∧
      e.uid ∉ ids ++ reserved d ∧ d.p.x.file.papers e.uid = none

theorem registered (d ids xs c complete) :
    register d ids xs c complete = true ↔ Recorded d ids xs c complete := by
  have nil {α : Type} (o : Option α) : o.isNone = true ↔ o = none := by cases o <;> simp
  simp [register,Recorded,nil,List.all_eq_true,Trace.ordered_iff,and_assoc]

structure Row where
  basis : Quote
  sent : Nat
  account : Account
  deriving Repr, DecidableEq

def post (q : Quote) (xs : List Step) : Row :=
  ⟨q,repaid xs,settle (face q) (repaid xs)⟩

def applyTo (p : Payment) (q : Quote) (xs : List Step) : Option Row :=
  if xs.all (allows p (face q) xs) then some (post q xs) else none

def Applied (p : Payment) (q : Quote) (xs : List Step) (r : Row) :=
  (∀ e ∈ xs, Matches p (face q) xs e) ∧ r.basis = q ∧
    Collected xs r.sent ∧ Balances (face q) r.sent r.account

theorem posting (p q xs r) : applyTo p q xs = some r ↔ Applied p q xs r := by
  cases r
  simp only [applyTo,Settlement.Writ.Requests.gate,List.all_eq_true,allows_iff,post,
    Option.some.injEq,Row.mk.injEq,Applied,Settlement.Writ.received,← settle_iff]
  constructor
  · rintro ⟨v,rfl,rfl,rfl⟩
    exact ⟨v,rfl,rfl,rfl⟩
  · rintro ⟨v,rfl,rfl,rfl⟩
    exact ⟨v,rfl,rfl,rfl⟩

def single (d : File) (t : Terms) (xs : List Step) (c : Moment) (full : Evidence) : Option Row := do
  let a ← first d t
  if register d [d.p.actual.uid] xs c full then applyTo d.p a xs else none

theorem single_iff (d t xs c full r) :
    single d t xs c full = some r ↔ First d t r.basis ∧
    Recorded d [d.p.actual.uid] xs c full ∧ Applied d.p r.basis xs r := by
  simp only [single,bind,Option.bind_eq_some,opening,Settlement.Writ.Requests.gate,
    registered,posting]
  constructor
  · rintro ⟨q,h,v,a⟩
    rw [a.2.1]
    exact ⟨h,v,a⟩
  · exact fun ⟨h,v,a⟩ => ⟨_,h,v,a⟩

def evaluate (d : File) (m : Money) (t u : Terms) (xs : List Step)
    (c : Moment) (full : Evidence) : Option (Row × Row) := do
  let (a,b) ← pair d m t u
  if register d [d.p.actual.uid,m.uid] xs c full then
    let r ← applyTo d.p a (part d.p.actual.uid xs)
    let s ← applyTo (next d m) b (part m.uid xs)
    some (r,s)
  else none

def History (d : File) (m : Money) (t u : Terms) (xs : List Step)
    (c : Moment) (full : Evidence) (r s : Row) :=
  Pair d m t u r.basis s.basis ∧ Recorded d [d.p.actual.uid,m.uid] xs c full ∧
    Applied d.p r.basis (part d.p.actual.uid xs) r ∧ Applied (next d m) s.basis (part m.uid xs) s

theorem history (d m t u xs c full r s) :
    evaluate d m t u xs c full = some (r,s) ↔ History d m t u xs c full r s := by
  simp only [evaluate,bind,Option.bind_eq_some,Settlement.Writ.Requests.gate,
    registered,posting,Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a,b⟩,k,g,r',l,s',j,rfl,rfl⟩
    unfold History
    rw [l.2.1,j.2.1]
    exact ⟨(pair_iff ..).mp k,g,l,j⟩
  · rintro ⟨k,g,l,j⟩
    exact ⟨_,(pair_iff ..).mpr k,g,r,l,s,j,rfl,rfl⟩

theorem partition (i j : Key) (ne : i ≠ j) (xs : List Step)
    (all : ∀ e ∈ xs, key e ∈ [i,j]) :
    repaid xs = repaid (part i xs) + repaid (part j xs) := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    have h := all e (.head _)
    have tail := ih (fun y m => all y (.tail _ m))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    unfold part at tail ⊢
    rcases h with hi|hi <;>
      simp [List.filter_cons,hi,ne,Ne.symm ne,repaid,tail,Nat.add_assoc,Nat.add_left_comm]

def Closed (r : Row) :=
  r.account.openAmount = 0 ∧ r.account.extra = 0 ∧
  face r.basis = r.basis.cost.saved ∧ r.basis.cost.excess = 0



theorem value {p : Payment} {xs : List Step} {r : Row}
    (ok : Applied p r.basis xs r) :
    r.sent = repaid xs ∧ r.account.credited + r.account.openAmount = face r.basis ∧
    r.account.credited + r.account.extra = r.sent ∧ (face r.basis = 0 → r.sent = 0) := by
  obtain ⟨v,_,col,l,k,_⟩ := ok
  have e := (Settlement.Writ.received ..).mp col
  refine ⟨e.symm,l,k,fun n => ?_⟩
  cases xs with
  | nil => exact e.symm
  | cons a as => exact (Nat.ne_of_gt (v a (.head _)).1 n).elim

theorem settleRow {p : Payment} {t : Terms} {xs : List Step} {r : Row}
    (valid : r.basis.cost.Traced) (source : r.basis.recourse = claim p t r.basis.cost)
    (ok : Applied p r.basis xs r) :
    (r.basis.cost.Restored r.sent ↔ Closed r) ∧
    (r.account.extra = 0 → r.sent ≤ r.basis.cost.saved) ∧
    (r.account.extra = 0 → face r.basis = r.basis.cost.saved →
      r.sent + r.account.openAmount = r.basis.cost.saved ∧
      r.account.openAmount + r.basis.cost.excess + r.sent = r.basis.cost.uncovered) := by
  obtain ⟨_,cash,moved,zero⟩ := value ok
  have split := ok.2.2.2.2.2
  obtain ⟨cap,iffCap,pos⟩ := face_iff valid source
  have gap := (Position.gap valid).1
  have positive : 0 < face r.basis → face r.basis = r.basis.cost.saved :=
    fun v => iffCap.mpr (.inl (pos.mp v).1)
  rw [(Position.restoration valid _).2.1]
  unfold Closed
  by_cases z : face r.basis = 0
  · have := zero z
    omega
  · have := positive (Nat.pos_of_ne_zero z)
    omega

theorem oneBalance {d t xs c full r} (run : single d t xs c full = some r) :
    (r.basis.cost.Restored r.sent ↔ Closed r) ∧
    (r.account.extra = 0 → face r.basis = r.basis.cost.saved →
      r.sent + r.account.openAmount = r.basis.cost.saved ∧
      r.account.openAmount + r.basis.cost.excess + r.sent = r.basis.cost.uncovered) := by
  obtain ⟨h,_,a⟩ := (single_iff ..).mp run
  obtain ⟨_,_,_,tr,_,eq⟩ := base ((opening ..).mpr h)
  exact ⟨(settleRow tr eq a).1,(settleRow tr eq a).2.2⟩

variable {d : File} {m : Money} {t u : Terms} {xs : List Step}
  {c : Moment} {full : Evidence} {r s : Row}

theorem counted (run : evaluate d m t u xs c full = some (r,s)) :
    repaid xs = r.sent + s.sent ∧ r.account.credited + r.account.openAmount = face r.basis ∧
    s.account.credited + s.account.openAmount = face s.basis ∧
    r.account.credited + s.account.credited + (r.account.extra + s.account.extra) = repaid xs := by
  obtain ⟨k,h,i,j⟩ := (history ..).mp run
  have split := partition _ _ k.2.1.2.2 xs (fun e mem => (h.2.2.2 e mem).2.2.2.1)
  obtain ⟨a,b,f,_⟩ := value i
  obtain ⟨v,w,g,_⟩ := value j
  rw [← a,← v] at split
  exact ⟨split,b,w,by omega⟩



theorem balances (run : evaluate d m t u xs c full = some (r,s)) :
    let a := r.basis.cost
    let b := s.basis.cost
    ((a.join b).Restored (repaid xs) ↔
      a.excess = 0 ∧ b.excess = 0 ∧ repaid xs = a.saved + b.saved) ∧
    (a.Restored r.sent ↔ Closed r) ∧ (b.Restored s.sent ↔ Closed s) ∧
    (r.account.extra = 0 → s.account.extra = 0 →
      ((a.join b).Restored (repaid xs) ↔ Closed r ∧ Closed s)) := by
  obtain ⟨k,_,i,j⟩ := (history ..).mp run
  obtain ⟨x,y,seq,_,_,l,h⟩ := chain ((pair_iff ..).mpr k)
  obtain ⟨tr,save,_,ext⟩ := Position.linked x y seq
  obtain ⟨a,v,_⟩ := settleRow x l i
  obtain ⟨b,w,_⟩ := settleRow y h j
  refine ⟨?_,a,b,fun e f => ?_⟩
  · rw [(Position.restoration tr _).2.1,save,ext,Nat.add_eq_zero_iff]
    exact and_assoc
  · rw [(counted run).1,Position.both x y seq (v e) (w f),a,b]



theorem remaining (run : evaluate d m t u xs c full = some (r,s))
    (one : Ordinary d.p t) (two : Ordinary (next d m) u)
    (x : r.account.extra = 0) (y : s.account.extra = 0) :
    let z := r.basis.cost.join s.basis.cost
    let unpaid := r.account.openAmount + s.account.openAmount
    repaid xs + unpaid = z.saved ∧
    repaid xs + unpaid + z.excess = z.uncovered ∧
    (z.Restored (repaid xs) ↔ unpaid = 0 ∧ z.excess = 0) := by
  obtain ⟨k,_,i,j⟩ := (history ..).mp run
  obtain ⟨v,w,seq,_,_,l,h⟩ := chain ((pair_iff ..).mpr k)
  have a := ((face_iff v l).2.1).mpr (.inl one)
  have b := ((face_iff w h).2.1).mpr (.inl two)
  have u₁ := ((settleRow v l i).2.2 x a).1
  have u₂ := ((settleRow w h j).2.2 y b).1
  obtain ⟨tr,save,_,_⟩ := Position.linked v w seq
  have total := (counted run).1
  have gap := (Position.gap tr).1
  dsimp only
  rw [(Position.restoration tr _).2.1]
  omega




theorem defence {q : Quote} {v a lot reply z}
    (run : first d t = some q) (zero : t.counter = 0)
    (bill : Triangle.Batch.Answer.decideBill v d.p a lot reply = some (q.flow,z)) :
    z.net + z.challenged = q.cost.applied ∧
    (z.mayObject = true ↔ Notice.Attendance.acts v d.p a = some false) ∧
    ((∃ n, n ≤ z.net ∧ q.cost.Restored n) ↔ q.cost.excess = 0 ∧ z.challenged = 0) := by
  obtain ⟨_,_,_,tr,k,_⟩ := base run
  obtain ⟨may,amt,_⟩ := Triangle.Batch.Answer.effect bill
  have same : q.cost.applied = q.flow.used := congrArg Position.applied k
  have no : q.cost.counter = 0 := (congrArg Position.counter k).trans zero
  have used := (Position.gap tr).2.2.1
  refine ⟨amt.trans same.symm,may,?_⟩
  simp only [(Position.restoration tr _).2.1]
  constructor
  · rintro ⟨n,b,e,rfl⟩
    exact ⟨e,by omega⟩
  · rintro ⟨e,g⟩
    rw [g,Nat.add_zero] at amt
    exact ⟨q.cost.saved,by omega,e,rfl⟩



theorem results (d m t u xs c full r s) :
    evaluate d m t u xs c full = some (r,s) ↔
    (Opening d t r.basis ∧ Follows d m ∧
      Second d.p.x.demand.what.amount r.basis.flow m s.basis.flow ∧
      Describes (next d m) u s.basis) ∧
    Recorded d [d.p.actual.uid,m.uid] xs c full ∧
    Applied d.p r.basis (part d.p.actual.uid xs) r ∧
    Applied (next d m) s.basis (part m.uid xs) s := by
  rw [history,←pairFacts,pair_iff]
  rfl




theorem valuation (run : evaluate d m t u xs c full = some (r,s))
    (x : r.account.extra = 0) (y : s.account.extra = 0) :
    let a := r.basis.cost
    let b := s.basis.cost
    let unpaid := r.account.openAmount + s.account.openAmount
    let nominal := repaid xs + unpaid
    nominal = face r.basis + face s.basis ∧
    ((a.join b).Restored nominal ↔
      (a.join b).Creditor ∧ (Ordinary d.p t ∨ a.saved = 0) ∧
      (Ordinary (next d m) u ∨ b.saved = 0)) ∧
    ((a.join b).Restored (repaid xs) ↔ (a.join b).Restored nominal ∧ unpaid = 0) := by
  obtain ⟨k,_,_,_⟩ := (history ..).mp run
  obtain ⟨v,w,seq,_,_,l,h⟩ := chain ((pair_iff ..).mpr k)
  obtain ⟨le₁,f₁,_⟩ := face_iff v l
  obtain ⟨le₂,f₂,_⟩ := face_iff w h
  obtain ⟨tr,save,_,_⟩ := Position.linked v w seq
  have equiv := (Position.gap tr).2.2.2.2
  obtain ⟨_,a,b,pay⟩ := counted run
  dsimp only
  rw [← f₁,← f₂,← equiv,(Position.restoration tr _).2.1,(Position.restoration tr _).2.1]
  have gap := (Position.gap tr).1
  omega

end Dogma.Secondary.RecoverCost
