import Dogma.PaperRoute
import Dogma.AwardRoom




set_option autoImplicit false
namespace Dogma.Personal.PaperRoute
open Papers.Listing (Sheet required)
open LaterPapers (Episode Silence)
open Injury.Selection (Coverage)

def Missing (x : File) (z : Title) (t : Moment) (p : Sheet) :=
  Needed x p ∧ ¬ Handed x z t p

def Late (x : File) (z : Title) (t : Moment) :=
  (limit x).earlier t = true ∧ ∃ p, Missing x z t p

def Breach (x : File) (z : Title) (e : Episode) :=
  (limit x).earlier e.atTime = true ∧
  ∃ p, p.id ∈ e.papers ∧ Missing x z e.atTime p

theorem onOne (x z e k) (h : e.papers = [k]) :
    Breach x z e ↔ (limit x).earlier e.atTime = true ∧
      ∃ p, p.id = k ∧ Missing x z e.atTime p := by simp [Breach,h]

theorem onlyNamed (x z e) (h : Breach x z e) : Late x z e.atTime := by
  obtain ⟨a,p,_,b⟩ := h
  exact ⟨a,p,b⟩

private theorem nonempty (ps : List Sheet) : 0 < ps.length ↔ ∃ p, p ∈ ps := by
  cases ps with
  | nil => simp
  | cons p ps => exact ⟨fun _ => ⟨p,List.mem_cons_self ..⟩,fun _ => Nat.succ_pos _⟩

def charge (x : File) (t : Moment) (ps : List Sheet) :=
  Papers.due ⟨none,limit x,fine x,0,false⟩ t ps.length

def loss (x : File) (e : Episode) (ps : List Sheet) :=
  Papers.due ⟨none,limit x,none,e.gross - e.covered,e.related == .yes⟩ e.atTime
    (ps.filter fun p => decide (p.id ∈ e.papers)).length

def ChargeDue (x : File) (z : Title) (t : Moment) (n : Nat) :=
  (Late x z t → n = (fine x).getD 0) ∧ (¬ Late x z t → n = 0)

def LossDue (x : File) (z : Title) (e : Episode) (n : Nat) :=
  (Breach x z e ∧ e.related = .yes → n + min e.covered e.gross = e.gross) ∧
  (¬ (Breach x z e ∧ e.related = .yes) → n = 0)

theorem charge_iff (x z t n) :
    charge x t (pending x z t) = n ↔ ChargeDue x z t n := by
  have g : (0 < (pending x z t).length ∧ (limit x).earlier t = true) ↔ Late x z t := by
    rw [and_comm,nonempty]
    simp only [pending_iff,Late,Missing]
  simp only [charge,Papers.due,Option.getD_none,ChargeDue]
  by_cases k : Late x z t
  · rw [if_pos (g.mpr k)]
    simp only [k, true_implies, not_true_eq_false, false_implies, and_true, ite_self]
    exact eq_comm
  · rw [if_neg (mt g.mp k)]
    simp [k]
    exact eq_comm

theorem loss_iff (x z e n) :
    loss x e (pending x z e.atTime) = n ↔ LossDue x z e n := by
  have g :
      (0 < ((pending x z e.atTime).filter fun p => decide (p.id ∈ e.papers)).length ∧
        (limit x).earlier e.atTime = true) ↔ Breach x z e := by
    rw [and_comm,nonempty]
    simp only [Breach,Missing,List.mem_filter,decide_eq_true_eq,pending_iff]
    exact and_congr_right fun _ => exists_congr fun _ => and_comm
  simp only [loss,Papers.due,Option.getD_none,LossDue,beq_iff_eq]
  by_cases b : Breach x z e
  · rw [if_pos (g.mpr b)]
    by_cases k : e.related = .yes <;> simp [b,k] <;> omega
  · rw [if_neg (mt g.mp b)]
    simp [b]
    exact eq_comm


def sanction (x : File) (t : Moment) := do
  let (z,some ps) ← inspect x t | none
  return (z,charge x t ps)

theorem sanction_iff (x t z n) :
    sanction x t = some (z,n) ↔ Acquired x.funds z ∧ Facts x z t ∧ ChargeDue x z t n := by
  simp only [sanction,bind,Option.bind_eq_some,← charge_iff]
  constructor
  · rintro ⟨⟨u,_|ps⟩,h,k⟩
    · contradiction
    · cases k
      obtain ⟨a,f,r⟩ := (inspect_iff ..).mp h
      exact ⟨a,f,by rw [(remainder_iff ..).mpr r]⟩
  · rintro ⟨a,f,rfl⟩
    exact ⟨_,(inspect_iff ..).mpr ⟨a,f,(remainder_iff ..).mp rfl⟩,rfl⟩

theorem positiveSanction (x t z n) (pos : 0 < n) :
    sanction x t = some (z,n) ↔ Acquired x.funds z ∧ Facts x z t ∧
      Late x z t ∧ fine x = some n := by
  rw [sanction_iff]
  cases g : fine x <;> by_cases b : Late x z t <;>
    simp [ChargeDue,b,g,Nat.ne_of_gt pos,eq_comm]




structure Request where
  episode : Episode
  lossKey : Key
  feeKey : Key
  payments : List (Item Delivery)
  recorded : Evidence
  asked : Nat
  deriving DecidableEq, Repr

def receipts (k : Key) : List (Item Delivery) → Nat
  | [] => 0
  | m :: ms => (if m.what.forKey = k then m.what.units else 0) + receipts k ms

def Request.compensated (q : Request) := receipts q.lossKey q.payments
def Request.paidFee (q : Request) := receipts q.feeKey q.payments

def events (x : File) :=
  x.funds.first.cash.uid :: x.funds.second.actual.uid ::
    (x.funds.second.previous.map Item.uid ++ x.events.map fun a => a.packet.uid)

def cashOK (x : File) (q : Request) (m : Item Delivery) :=
  m.deal = x.funds.cover.original.deal ∧ m.what.giver = x.funds.cover.i.creditor ∧
  m.what.recipient = x.funds.cover.i.surety ∧ m.what.object = x.funds.cover.original.object ∧
  q.episode.atTime.earlier m.time = true ∧ m.time.through x.funds.second.cut = true ∧
  0 < m.what.units ∧ m.uid ∉ events x

instance (x q m) : Decidable (cashOK x q m) := by unfold cashOK; infer_instance

def recorded (x : File) (z : Title) (q : Request) :=
  LaterPapers.address (context x z) q.episode && q.lossKey != q.feeKey &&
  q.recorded == .yes && Trace.ordered q.payments && q.payments.all (fun m => decide (cashOK x q m))

def Record (x : File) (z : Title) (q : Request) :=
  LaterPapers.Addressed (context x z) q.episode ∧ q.lossKey ≠ q.feeKey ∧
  q.recorded = .yes ∧ Trace.Admissible q.payments ∧ ∀ m ∈ q.payments, cashOK x q m

theorem recorded_iff (x z q) : recorded x z q = true ↔ Record x z q := by
  simp [recorded,Record,LaterPapers.address_iff,Trace.ordered_iff,List.all_eq_true,and_assoc]

def known (x : File) (z : Title) (q : Request) :=
  recorded x z q && (q.episode.related == .yes || q.episode.related == .no)

def Known (x : File) (z : Title) (q : Request) :=
  Record x z q ∧ (q.episode.related = .yes ∨ q.episode.related = .no)

theorem known_iff (x z q) : known x z q = true ↔ Known x z q := by
  simp [known,Known,recorded_iff]



def feeBalance (x : File) (q : Request) := do
  let (z,p) ← sanction x q.episode.atTime
  if recorded x z q = true ∧ q.paidFee ≤ p then some (z,p,p - q.paidFee)
  else none

theorem feeBalance_iff (x q z p a) :
    feeBalance x q = some (z,p,a) ↔ Acquired x.funds z ∧ Facts x z q.episode.atTime ∧
      ChargeDue x z q.episode.atTime p ∧ Record x z q ∧ q.paidFee + a = p := by
  simp only [feeBalance,bind,Option.bind_eq_some,← recorded_iff]
  constructor
  · rintro ⟨⟨y,b⟩,h,g⟩
    split at g
    · rename_i ok
      cases g
      obtain ⟨a,f,d⟩ := (sanction_iff ..).mp h
      exact ⟨a,f,d,ok.1,by omega⟩
    contradiction
  · rintro ⟨i,f,d,r,eq⟩
    have le : q.paidFee ≤ p := by omega
    have diff : p - q.paidFee = a := by omega
    exact ⟨_,(sanction_iff ..).mpr ⟨i,f,d⟩,by simp only [r,le,and_self,if_true,diff]⟩



def ground (x : File) (s : Silence) : Option LaterPapers.Ground :=
  if x.agreement.isNone then some .withoutPact
  else if s = .retainLoss then some .supplementary else none

def Basis (x : File) (s : Silence) (g : LaterPapers.Ground) :=
  (x.agreement = none ∧ g = .withoutPact) ∨
  (x.agreement ≠ none ∧ s = .retainLoss ∧ g = .supplementary)

theorem ground_iff (x s g) : ground x s = some g ↔ Basis x s g := by
  cases h : x.agreement <;> cases s <;> simp [ground,Basis,h,eq_comm]

structure Quote where
  basis : LaterPapers.Ground
  fee : Nat
  net : Nat
  deriving DecidableEq, Repr

def quote (x : File) (q : Request) (s : Silence) : Option (Title × Quote) := do
  let (z,some ps) ← inspect x q.episode.atTime | none
  let g ← ground x s
  if known x z q then
    some (z,⟨g,charge x q.episode.atTime ps,loss x q.episode ps⟩)
  else none

def Assessed (x : File) (q : Request) (s : Silence) (z : Title) (b : Quote) :=
  Acquired x.funds z ∧ Facts x z q.episode.atTime ∧ Known x z q ∧ Basis x s b.basis ∧
  ChargeDue x z q.episode.atTime b.fee ∧ LossDue x z q.episode b.net

theorem quote_iff (x q s z b) : quote x q s = some (z,b) ↔ Assessed x q s z b := by
  simp only [quote,bind,Option.bind_eq_some,Assessed,← known_iff,← ground_iff,
    ← charge_iff,← loss_iff]
  constructor
  · rintro ⟨⟨u,_|ps⟩,h,k⟩
    · contradiction
    obtain ⟨g,basis,res⟩ := (Option.bind_eq_some ..).mp k
    split at res
    · rename_i ok
      cases res
      obtain ⟨a,f,r⟩ := (inspect_iff ..).mp h
      rw [← (remainder_iff ..).mpr r]
      exact ⟨a,f,ok,basis,rfl,rfl⟩
    · contradiction
  · cases b
    rintro ⟨a,f,k,g,h,u⟩
    dsimp only at g h u
    subst_vars
    refine ⟨_,(inspect_iff ..).mpr ⟨a,f,(remainder_iff ..).mp rfl⟩,?_⟩
    simp only [g,Option.bind,k,if_true]



inductive Mode where
  | offset (v : Coverage)
  | cumulative
  deriving DecidableEq, Repr

def budget (m : Mode) (b : Quote) (f : Nat) :=
  match m with
  | .offset v => Injury.Selection.Awards.available v .offset .damages b.fee b.net f 0
  | .cumulative => Injury.Selection.Awards.available .received .cumulative .damages b.fee b.net f 0

def credit (m : Mode) (b : Quote) (f : Nat) :=
  match m with
  | .offset .received => min f b.net
  | .offset .accrued => min b.fee b.net
  | .cumulative => 0

theorem budget_eq (m b f) (h : f ≤ b.fee) : budget m b f + credit m b f = b.net := by
  cases m with
  | offset v =>
    cases v <;> simp [budget,credit,Injury.Selection.Awards.available,Injury.Selection.Awards.room,
      Injury.Selection.Awards.limits] <;> omega
  | cumulative =>
    simp [budget,credit,Injury.Selection.Awards.available,Injury.Selection.Awards.room,Injury.Selection.Awards.limits]
    omega




def room (x : File) (q : Request) (s : Silence) (m : Mode) (u : Nat) := do
  let (z,b) ← quote x q s
  let f := q.paidFee + u
  let d := budget m b f
  if f ≤ b.fee ∧ q.compensated ≤ d then
    some (z,b,min q.asked (d - q.compensated))
  else none

def Ceiling (q : Request) (m : Mode) (b : Quote) (u a : Nat) :=
  let c := credit m b (q.paidFee + u)
  q.paidFee + u ≤ b.fee ∧ c + q.compensated ≤ b.net ∧
  a ≤ q.asked ∧ c + q.compensated + a ≤ b.net ∧
  (a = q.asked ∨ c + q.compensated + a = b.net)

theorem room_iff (x q s m u z b a) :
    room x q s m u = some (z,b,a) ↔ Assessed x q s z b ∧ Ceiling q m b u a := by
  simp only [room,bind,Option.bind_eq_some,← quote_iff,Ceiling]
  constructor
  · rintro ⟨⟨y,d⟩,h,g⟩
    dsimp only at g
    split at g
    · rename_i ok
      cases g
      have eq := budget_eq m b _ ok.1
      exact ⟨h,by omega⟩
    contradiction
  · rintro ⟨h,hf,hd,r⟩
    have eq := budget_eq m b _ hf
    have le : q.compensated ≤ budget m b (q.paidFee + u) := by omega
    have sz : min q.asked (budget m b (q.paidFee + u) - q.compensated) = a := by omega
    exact ⟨_,h,by simp only [hf,le,and_self,if_true,sz]⟩


def possible (x : File) (q : Request) (s : Silence) (m : Mode) (u n : Nat) :=
  (room x q s m u).map fun r => decide (n ≤ r.2.2)

def Within (q : Request) (m : Mode) (b : Quote) (u n : Nat) :=
  q.paidFee + u ≤ b.fee ∧ n ≤ q.asked ∧
  credit m b (q.paidFee + u) + q.compensated + n ≤ b.net

theorem possible_iff (x q s m u n) :
    possible x q s m u n = some true ↔
      ∃ z b, Assessed x q s z b ∧ Within q m b u n := by
  simp only [possible,Option.map_eq_some',decide_eq_true_eq]
  constructor
  · rintro ⟨⟨z,b,a⟩,h,le⟩
    obtain ⟨g,cap⟩ := (room_iff ..).mp h
    refine ⟨z,b,g,?_⟩
    simp only [Within,Ceiling] at *
    omega
  · rintro ⟨z,b,g,c⟩
    let a := min q.asked (b.net - (credit m b (q.paidFee + u) + q.compensated))
    refine ⟨(z,b,a),(room_iff ..).mpr ⟨g,?_⟩,?_⟩ <;>
      simp only [a,Within,Ceiling] at * <;> omega

theorem noDouble (x q s v u n)
    (h : possible x q s (.offset v) u n = some true) :
    min q.episode.covered q.episode.gross +
      min (q.paidFee + u) (q.episode.gross - q.episode.covered) +
      q.compensated + n ≤ q.episode.gross := by
  obtain ⟨z,b,⟨_,_,_,_,_,lossDue⟩,cap⟩ := (possible_iff ..).mp h
  have bound : b.net ≤ q.episode.gross - q.episode.covered := by
    by_cases k : Breach x z q.episode ∧ q.episode.related = .yes
    · have := lossDue.1 k
      omega
    rw [lossDue.2 k]
    omega
  cases v <;> simp only [Within,credit] at cap <;> omega

theorem noRepeat (x q s m u n)
    (h : possible x q s m u n = some true) :
    q.compensated + n ≤ q.episode.gross - q.episode.covered := by
  obtain ⟨z,b,⟨_,_,_,_,_,lossDue⟩,_,_,cap⟩ := (possible_iff ..).mp h
  by_cases k : Breach x z q.episode ∧ q.episode.related = .yes
  · have := lossDue.1 k
    omega
  have := lossDue.2 k
  omega



theorem ordinary_iff (x q s m n) (absent : x.agreement = none) (pos : 0 < n) :
    possible x q s m 0 n = some true ↔
      (∃ z, Acquired x.funds z ∧ Facts x z q.episode.atTime ∧ Known x z q ∧
        Breach x z q.episode) ∧ q.episode.related = .yes ∧ q.paidFee = 0 ∧
        n ≤ q.asked ∧ q.episode.covered + q.compensated + n ≤ q.episode.gross := by
  rw [possible_iff]
  have zero (b : Quote) (fb : b.fee = 0) (f : q.paidFee = 0) :
      credit m b (q.paidFee + 0) = 0 := by
    cases m with
    | offset v => cases v <;> simp [credit,fb,f]
    | cumulative => rfl
  constructor
  · rintro ⟨z,b,⟨a,h,k,_,fee,lossDue⟩,cap,ask,le⟩
    have fb : b.fee = 0 := by
      by_cases g : Late x z q.episode.atTime
      · simpa [fine,absent] using fee.1 g
      exact fee.2 g
    have cause : Breach x z q.episode ∧ q.episode.related = .yes := by
      apply Classical.byContradiction
      intro hn
      have := lossDue.2 hn
      omega
    have := lossDue.1 cause
    exact ⟨⟨z,a,h,k,cause.1⟩,cause.2,by omega,ask,by omega⟩
  · rintro ⟨⟨z,a,h,k,g⟩,rel,f,ask,le⟩
    let b : Quote := ⟨.withoutPact,0,q.episode.gross - q.episode.covered⟩
    refine ⟨z,b,⟨a,h,k,Or.inl ⟨absent,rfl⟩,?_,?_⟩,?_,ask,?_⟩
    · simp [ChargeDue,b,fine,absent]
    · simp [LossDue,b,g,rel]
      omega
    · simp [b,f]
    · rw [zero b rfl f]
      dsimp only [b]
      omega



theorem post (k ms) (m : Item Delivery) :
    receipts k (ms ++ [m]) = receipts k ms +
      (if m.what.forKey = k then m.what.units else 0) := by
  induction ms with
  | nil => simp [receipts]
  | cons e es ih =>
    change _ + receipts k (es ++ [m]) = _
    rw [ih,receipts,Nat.add_assoc]

theorem afterPayment (x : File) (q : Request) (s m u n) (p : Item Delivery) (id : p.what.forKey = q.lossKey)
    (h : possible x {q with payments := q.payments ++ [p]} s m u n = some true) :
    q.compensated + p.what.units + n ≤ q.episode.gross - q.episode.covered := by
  simpa only [Request.compensated,post,id,if_true] using noRepeat _ _ _ _ _ _ h

end Dogma.Personal.PaperRoute
