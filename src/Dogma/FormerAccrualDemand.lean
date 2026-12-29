import Dogma.FormerAccrualDecision






set_option autoImplicit false
namespace Dogma.FormerAccrual
open Personal.Amend.FormerRate.Period (Text)
open Personal hiding Text

inductive Timing where
  | daily
  | atEnd
  deriving DecidableEq, Repr



structure Return where
  day : Nat := 0
  units : Nat := 0
  deriving DecidableEq, Repr

def Proper (f : File) (p : Return) :=
  p.units = 0 ∨ (f.day ≤ p.day ∧ p.day ≤ f.loan.cut ∧
    f.old.firstDay ≤ p.day ∧ f.new.firstDay ≤ p.day ∧
    p.units ≤ f.old.edition.price.principal ∧ p.units ≤ f.new.edition.price.principal)
instance (f : File) (p : Return) : Decidable (Proper f p) := by
  unfold Proper
  infer_instance

def tailDays (t : Text) (p : Return) (u : Nat) :=
  min u t.edition.price.due - max p.day t.firstDay
def deduction (t : Text) (p : Return) (u : Nat) :=
  p.units * t.edition.price.percent * tailDays t p u
def priorEarned (f : File) (p : Return) :=
  oldAt f f.loan.cut - deduction f.old p f.loan.cut
def revisedEarned (f : File) (p : Return) :=
  newAt f f.loan.cut - deduction f.new p f.loan.cut

theorem no_return (f : File) (p : Return) (h : p.units = 0) :
    priorEarned f p = oldAt f f.loan.cut ∧ revisedEarned f p = newAt f f.loan.cut := by
  simp [priorEarned,revisedEarned,deduction,h]

def onBalance (t : Text) (p : Return) (u : Nat) :=
  (t.edition.price.principal - p.units) * t.edition.price.percent * tailDays t p u



theorem earned_split (f : File) (p : Return) (ok : Proper f p) (paid : 0 < p.units) :
    priorEarned f p = oldAt f p.day + onBalance f.old p f.loan.cut ∧
    revisedEarned f p = newAt f p.day + onBalance f.new p f.loan.cut := by
  obtain ⟨a,b,c,d,i,j⟩ := ok.resolve_left (Nat.ne_of_gt paid)
  have split (t : Text) (u : p.units ≤ t.edition.price.principal) :
      daily t * tailDays t p f.loan.cut =
        onBalance t p f.loan.cut + deduction t p f.loan.cut := by
    unfold daily onBalance deduction
    rw [← Nat.add_mul,← Nat.add_mul,Nat.sub_add_cancel u]
  have oldSplit : min f.loan.cut f.old.edition.price.due - f.old.firstDay =
      min p.day f.old.edition.price.due - f.old.firstDay + tailDays f.old p f.loan.cut := by
    unfold tailDays; omega
  have first : past f f.loan.cut = past f p.day := by unfold past; omega
  have last : future f f.loan.cut = future f p.day + tailDays f.new p f.loan.cut := by
    unfold future tailDays; omega
  constructor
  · rw [priorEarned,oldAt,oldSplit,Nat.mul_add,split f.old i,← Nat.add_assoc,
      Nat.add_sub_cancel]; rfl
  · rw [revisedEarned,newAt,first,last,Nat.mul_add,split f.new j,← Nat.add_assoc,
      ← Nat.add_assoc,Nat.add_sub_cancel]; rfl




structure Request where
  link : Personal.Amend.Chain.Parties
  amount : Nat
  timing : Timing := .atEnd
  capital : Return := {}
  byDebtor : Nat := 0
  bySurety : Nat := 0
  source : Routes.Source := .regular
  reply : Obligations.Surety.Reply := .notRequested
  direct : Nat := 0

def outstandingBase (f : File) (p : Return) (g : Ground) :=
  if g = .blocked then priorEarned f p else revisedEarned f p
def promisedBase (f : File) (p : Return) (g : Ground) :=
  if g = .blocked ∨ g = .retained then priorEarned f p else revisedEarned f p

def startBalance (f : File) (q : Request) (g : Ground) : Routes.Position :=
  ⟨outstandingBase f q.capital g,
   if covers f .interest then min (1000*f.loan.cap) (promisedBase f q.capital g) else 0⟩


theorem room_bridge (f : File) (q : Request) (g : Ground) (r : RecordOK f)
    (a : f.old.edition.price.due ≤ f.loan.cut) (b : f.new.edition.price.due ≤ f.loan.cut)
    (h : q.capital.units = 0) :
    min (startBalance f q g).face (startBalance f q g).free =
      min (1000*f.loan.cap) (room f g .interest) := by
  obtain ⟨o,n⟩ := at_maturity f _ a b r
  obtain ⟨i,j⟩ := no_return f q.capital h
  cases g <;> cases k : covers f .interest <;>
    simp [startBalance,outstandingBase,promisedBase,room,face,backingPart,before,after,
      Personal.Volume.slice,Personal.Volume.net,k,i,j,o,n] <;> omega




def receipts (z : Routes.Position) (q : Request) : Option Routes.Position := do
  let a ← if q.byDebtor = 0 then some z else Routes.post z (.receiptD q.byDebtor)
  if q.bySurety = 0 then some a else Routes.post a (.receiptP q.bySurety)

theorem receipts_iff (z : Routes.Position) (q : Request) (w : Routes.Position) :
    receipts z q = some w ↔
    w.face + q.byDebtor + q.bySurety = z.face ∧ w.free + q.bySurety = z.free := by
  rcases w with ⟨d,c⟩
  rcases z with ⟨u,v⟩
  by_cases a : q.byDebtor = 0 <;> by_cases b : q.bySurety = 0 <;>
    simp [receipts,Routes.post,a,b,Option.bind_eq_some] <;> try omega
  constructor
  · rintro ⟨_,⟨_,rfl⟩,h⟩; simp only at h; omega
  · intro h
    refine ⟨⟨u - q.byDebtor,v⟩,⟨by omega,rfl⟩,?_⟩
    simp only; omega

def ripe (f : File) (q : Request) (g : Ground) :=
  q.timing = .daily ∨ ((current f g).edition.price.due ≤ f.loan.cut ∧
    (backing f g).edition.price.due ≤ f.loan.cut)
instance (f : File) (q : Request) (g : Ground) : Decidable (ripe f q g) := by
  unfold ripe
  infer_instance

def capacity (f : File) (q : Request) (g : Ground) (z : Routes.Position) :=
  if ripe f q g then Routes.seek q.source q.reply (.together .uncovered) q.direct z.face z.free
  else 0



def Reach (f : File) (q : Request) (g : Ground) (n : Nat) :=
  ripe f q g ∧ covers f .interest = true ∧
  n + q.bySurety ≤ 1000*f.loan.cap ∧
  n + q.bySurety ≤ promisedBase f q.capital g ∧
  n + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g ∧
  (q.source = .regular ∨
    ((q.reply = .refused ∨ q.reply = .reasonableTimeExpired) ∧
      n + q.direct + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g))

theorem capacity_iff (f : File) (q : Request) (g : Ground) (z : Routes.Position)
    (h : receipts (startBalance f q g) q = some z) (n : Nat) (pos : 0 < n) :
    n ≤ capacity f q g z ↔ Reach f q g n := by
  obtain ⟨a,b⟩ := (receipts_iff ..).mp h
  simp only [startBalance] at a b
  unfold capacity Reach
  split
  · rename_i k
    rw [Routes.bound _ _ _ _ _ _ _ pos]
    have u : n ≤ z.free ↔ covers f .interest = true ∧
        n + q.bySurety ≤ 1000*f.loan.cap ∧ n + q.bySurety ≤ promisedBase f q.capital g := by
      cases c : covers f .interest <;> simp [c] at b ⊢ <;> omega
    have v : n ≤ z.face ↔ n + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g := by
      omega
    have w : n + q.direct ≤ z.face ↔
        n + q.direct + q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g := by omega
    simp [u,v,w,k,and_assoc]
  · rename_i k
    simp [k,Nat.ne_of_gt pos]

structure Answer where
  ground : Ground
  debt : Text
  basis : Text
  left : Routes.Position
  available : Nat
  grant : Nat
  deriving Repr, DecidableEq

def quote (f : File) (q : Request) (g : Ground) (z : Routes.Position) : Answer :=
  let m := capacity f q g z
  ⟨g,current f g,backing f g,z,m,min q.amount m⟩

def eligible (f : File) (q : Request) :=
  q.link = f.loan.link ∧ 0 < q.amount ∧ Proper f q.capital
instance (f : File) (q : Request) : Decidable (eligible f q) := by
  unfold eligible
  infer_instance



def evaluate (f : File) (q : Request) : List Answer :=
  if eligible f q then
    (grounds f).bind fun g =>
      match receipts (startBalance f q g) q with
      | none => []
      | some z => [quote f q g z]
  else []

def Facts (f : File) (q : Request) (g : Ground) :=
  RecordOK f ∧ Basis f g ∧ eligible f q ∧
  q.byDebtor + q.bySurety ≤ outstandingBase f q.capital g ∧
  q.bySurety ≤ 1000*f.loan.cap ∧ q.bySurety ≤ promisedBase f q.capital g ∧
  (q.bySurety = 0 ∨ covers f .interest = true)

theorem branch_iff (f : File) (q : Request) (g : Ground) :
    Facts f q g ↔ g ∈ grounds f ∧ eligible f q ∧
      ∃ z, receipts (startBalance f q g) q = some z := by
  simp only [Facts,grounds_iff,receipts_iff,startBalance,and_assoc]
  apply and_congr_right; intro
  apply and_congr_right; intro
  apply and_congr_right; intro
  cases covers f .interest <;> simp <;>
    constructor
  · exact fun h => ⟨⟨outstandingBase f q.capital g - q.byDebtor,0⟩,by simp only; omega⟩
  · rintro ⟨z,h⟩; omega
  · exact fun h => ⟨⟨outstandingBase f q.capital g - q.byDebtor - q.bySurety,
      min (1000*f.loan.cap) (promisedBase f q.capital g) - q.bySurety⟩,by simp only; omega⟩
  · rintro ⟨z,h⟩; omega

theorem entry (f : File) (q : Request) (a : Answer) :
    a ∈ evaluate f q ↔ eligible f q ∧ ∃ g ∈ grounds f, ∃ z,
      receipts (startBalance f q g) q = some z ∧ quote f q g z = a := by
  unfold evaluate
  split
  · rename_i h
    rw [Joint.collect, and_iff_right h]
    apply exists_congr; intro g
    apply and_congr_right; intro
    cases receipts (startBalance f q g) q <;> simp [eq_comm]
  · rename_i h
    simp [h]



def Result (f : File) (q : Request) (a : Answer) :=
  Facts f q a.ground ∧ a.debt = current f a.ground ∧ a.basis = backing f a.ground ∧
  a.left.face + q.byDebtor + q.bySurety = outstandingBase f q.capital a.ground ∧
  a.left.free + q.bySurety =
    (if covers f .interest then min (1000*f.loan.cap) (promisedBase f q.capital a.ground) else 0) ∧
  (∀ n, 0 < n → (n ≤ a.available ↔ Reach f q a.ground n)) ∧
  a.grant ≤ q.amount ∧ a.grant ≤ a.available ∧ (a.grant = q.amount ∨ a.grant = a.available)

theorem evaluate_iff (f : File) (q : Request) (a : Answer) :
    a ∈ evaluate f q ↔ Result f q a := by
  rw [entry]
  constructor
  · rintro ⟨k,g,y,z,p,rfl⟩
    obtain ⟨d,s⟩ := (receipts_iff ..).mp p
    refine ⟨(branch_iff ..).mpr ⟨y,k,z,p⟩,rfl,rfl,d,s,capacity_iff f q g z p,?_⟩
    simp only [quote]; omega
  · rcases a with ⟨g,t,b,z,m,n⟩
    simp only [Result]
    rintro ⟨a,rfl,rfl,d,s,e,r⟩
    obtain ⟨y,k,_⟩ := (branch_iff ..).mp a
    have p := (receipts_iff (startBalance f q g) q z).mpr ⟨d,s⟩
    refine ⟨k,g,y,z,p,?_⟩
    have l (i : Nat) (pos : 0 < i) : i ≤ m ↔ i ≤ capacity f q g z :=
      (e i pos).trans (capacity_iff f q g z p i pos).symm
    have eq : m = capacity f q g z := by
      apply Nat.le_antisymm
      · by_cases pos : 0 < m
        · exact (l _ pos).mp (Nat.le_refl _)
        omega
      · by_cases pos : 0 < capacity f q g z
        · exact (l _ pos).mpr (Nat.le_refl _)
        omega
    simp [quote,← eq]; omega



theorem grant_iff (f : File) (q : Request) (a : Answer) (h : a ∈ evaluate f q)
    (n : Nat) (pos : 0 < n) :
    n ≤ a.grant ↔ n ≤ q.amount ∧ Reach f q a.ground n := by
  obtain ⟨_,_,_,_,_,e,r⟩ := (evaluate_iff ..).mp h
  rw [← e n pos]
  omega

theorem full_iff (f : File) (q : Request) (g : Ground) :
    (∃ a ∈ evaluate f q, a.ground = g ∧ a.grant = q.amount) ↔
      Facts f q g ∧ Reach f q g q.amount := by
  constructor
  · rintro ⟨a,h,rfl,e⟩
    have k := ((evaluate_iff ..).mp h).1
    exact ⟨k,((grant_iff f q a h q.amount k.2.2.1.2.1).mp (Nat.le_of_eq e.symm)).2⟩
  · rintro ⟨k,u⟩
    obtain ⟨y,i,z,p⟩ := (branch_iff ..).mp k
    exact ⟨quote f q g z,(entry ..).mpr ⟨i,g,y,z,p,rfl⟩,rfl,
      Nat.min_eq_left ((capacity_iff f q g z p _ i.2.1).mpr u)⟩



def Obstacle (f : File) (q : Request) (g : Ground) (n : Nat) :=
  (q.timing = .atEnd ∧ (f.loan.cut < (current f g).edition.price.due ∨
    f.loan.cut < (backing f g).edition.price.due)) ∨
  covers f .interest = false ∨
  1000*f.loan.cap < n + q.bySurety ∨
  promisedBase f q.capital g < n + q.bySurety ∨
  outstandingBase f q.capital g < n + q.byDebtor + q.bySurety ∨
  (q.source ≠ .regular ∧ ((q.reply ≠ .refused ∧ q.reply ≠ .reasonableTimeExpired) ∨
    outstandingBase f q.capital g < n + q.direct + q.byDebtor + q.bySurety))

theorem obstacle_iff (f : File) (q : Request) (g : Ground) (n : Nat) :
    Obstacle f q g n ↔ ¬ Reach f q g n := by
  have w : ¬ ripe f q g ↔ q.timing = .atEnd ∧
      (f.loan.cut < (current f g).edition.price.due ∨
       f.loan.cut < (backing f g).edition.price.due) := by
    cases e : q.timing <;> simp [ripe,e] <;> omega
  simp only [Obstacle,Reach,← w,Decidable.not_and_iff_or_not_not,not_or, Nat.not_le, Bool.not_eq_true]

theorem short_iff (f : File) (q : Request) (g : Ground) :
    (∃ a ∈ evaluate f q, a.ground = g ∧ a.grant < q.amount) ↔
      Facts f q g ∧ Obstacle f q g q.amount := by
  rw [obstacle_iff]
  constructor
  · rintro ⟨a,h,rfl,e⟩
    have k := ((evaluate_iff ..).mp h).1
    exact ⟨k,fun u => Nat.not_le_of_lt e
      ((grant_iff f q a h q.amount k.2.2.1.2.1).mpr ⟨Nat.le_refl _,u⟩)⟩
  · rintro ⟨k,u⟩
    obtain ⟨y,i,z,p⟩ := (branch_iff ..).mp k
    have m : ¬ q.amount ≤ capacity f q g z := fun h => u ((capacity_iff f q g z p _ i.2.1).mp h)
    refine ⟨quote f q g z,(entry ..).mpr ⟨i,g,y,z,p,rfl⟩,rfl,?_⟩
    simp only [quote]; omega

theorem empty_iff (f : File) (q : Request) (a : Answer) (h : a ∈ evaluate f q) :
    a.grant = 0 ↔ Obstacle f q a.ground 1 := by
  have p := ((evaluate_iff ..).mp h).1.2.2.1.2.1
  have l := grant_iff f q a h 1 (by decide)
  rw [and_iff_right (show 1 ≤ q.amount by omega)] at l
  rw [obstacle_iff,← l]
  omega


theorem request_only (f : File) (q : Request) (a : Answer) (h : a ∈ evaluate f q)
    (n : Nat) (pos : 0 < n) (u : n ≤ a.grant) :
    Routes.post a.left (.claimP n) = some a.left := by
  obtain ⟨_,_,_,d,s,_⟩ := (evaluate_iff ..).mp h
  obtain ⟨_,c,v,b,m,_⟩ := ((grant_iff f q a h n pos).mp u).2
  rw [if_pos c] at s
  simp only [Routes.post,if_pos (show 0 < n ∧ n ≤ min a.left.face a.left.free by omega)]



theorem from_input (f : File) (q : Request) (g : Ground) :
    (∃ a ∈ evaluate f q, a.ground = g ∧ a.grant = q.amount) ↔
    RecordOK f ∧ Basis f g ∧ eligible f q ∧ Reach f q g q.amount := by
  rw [full_iff]
  constructor
  · exact fun ⟨h,r⟩ => ⟨h.1,h.2.1,h.2.2.1,r⟩
  · rintro ⟨o,b,e,r⟩
    refine ⟨?_,r⟩
    obtain ⟨_,c,u,p,j,_⟩ := r
    exact ⟨o,b,e,by omega,by omega,by omega,.inr c⟩




theorem former_full (f : File) (q : Request) :
    (∃ a ∈ evaluate f q, a.debt = f.new ∧ a.basis = f.old ∧ a.grant = q.amount) ↔
    RecordOK f ∧ Authority f ∧ Documents f ∧
    Personal.Amend.FormerRate.Choice f.loan none f.edit.row false ∧
    ((∃ c, Growth f c) ∨ f.edit.row.otherHarm = true) ∧
    eligible f q ∧ (q.timing = .daily ∨
      (f.new.edition.price.due ≤ f.loan.cut ∧ f.old.edition.price.due ≤ f.loan.cut)) ∧
    covers f .interest = true ∧
    q.amount + q.bySurety ≤ 1000*f.loan.cap ∧
    q.amount + q.bySurety ≤ priorEarned f q.capital ∧
    q.amount + q.byDebtor + q.bySurety ≤ revisedEarned f q.capital ∧
    (q.source = .regular ∨ ((q.reply = .refused ∨ q.reply = .reasonableTimeExpired) ∧
      q.amount + q.direct + q.byDebtor + q.bySurety ≤ revisedEarned f q.capital)) := by
  have u : (∃ a ∈ evaluate f q, a.debt = f.new ∧ a.basis = f.old ∧ a.grant = q.amount) ↔
      ∃ a ∈ evaluate f q, a.ground = .retained ∧ a.grant = q.amount := by
    constructor
    · rintro ⟨a,h,d,s,k⟩
      obtain ⟨r,v,w,_⟩ := (evaluate_iff ..).mp h
      have ne : f.old ≠ f.new :=
        fun e => r.1.2.2.1 (congrArg (fun t : Text => t.edition.key) e)
      rw [v] at d
      rw [w] at s
      refine ⟨a,h,?_,k⟩
      cases x : a.ground with
      | blocked => rw [x] at d; exact (ne d).elim
      | retained => rfl
      | consent | neutral => rw [x] at s; exact (ne s.symm).elim
    · rintro ⟨a,h,g,k⟩
      obtain ⟨_,v,w,_⟩ := (evaluate_iff ..).mp h
      rw [g] at v w
      exact ⟨a,h,v,w,k⟩
  rw [u,from_input]
  simp [Basis,Adversity,Reach,ripe,current,backing,promisedBase,outstandingBase,and_assoc]

end Dogma.FormerAccrual
