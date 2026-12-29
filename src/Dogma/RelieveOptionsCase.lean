import Dogma.RelieveOptions




set_option autoImplicit false
namespace Dogma.Redress.Cap.Relieve








structure Case where
  file : Intent.File
  title : Forfeit.Title
  delay : Bool
  suit : Nature.Suit
  actor : Person
  vote : Evidence
  debtorAgrees : Bool
  trigger : Forfeit.Trigger
  episode : Option Moment
  losses : Bool
  penalty : Option Nat
  fineBar : Bool

def principal (h : Case) := h.file.entry.incident.debt
def event (h : Case) := h.file.entry.incident.event
def original (h : Case) := statutory h.file.entry h.file.statute
def charge (h : Case) := h.title.chosen.tariff.fine
def day (h : Case) : Forfeit.Day := ⟨Intent.live h.file,0,h.delay⟩
def fixed (h : Case) := h.title.chosen = ⟨.contract,⟨charge h,0,none⟩⟩




def ready (h : Case) :=
  h.actor == h.file.loss.victim && (h.vote == Evidence.yes || h.vote == Evidence.no) &&
  h.title.chosen == ⟨.contract,⟨charge h,0,none⟩⟩ && decide (0 < charge h) &&
  h.title.countervalue == Object.money h.file.loss.currency &&
  Forfeit.status .business .text h.title (day h) h.file.cut == Evidence.yes &&
  h.suit.obligation == principal h && h.suit.due.through (event h) && Nature.alive h.suit (event h)

def Linked (h : Case) :=
  h.actor = h.file.loss.victim ∧ (h.vote = .yes ∨ h.vote = .no) ∧
  fixed h ∧ 0 < charge h ∧ h.title.countervalue = .money h.file.loss.currency ∧
  Forfeit.Covered h.title (day h) h.file.cut ∧
  Fault.liable (Fault.resolve .business .text (Intent.live h.file) h.file.cut) = .yes ∧
  h.suit.obligation = principal h ∧ h.suit.due.through (event h) = true ∧
  Nature.alive h.suit (event h) = true

theorem linked_iff (h) : ready h = true ↔ Linked h := by
  simp only [ready,Linked,fixed,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    decide_eq_true_eq,Forfeit.right,and_assoc,day]

def Valid (h : Case) := Facts h.file .intent ∧ Linked h

theorem sameVictim (h) (ok : Valid h) :
    h.actor = (principal h).creditor ∧ h.file.terms.byParty = h.actor ∧
    h.title.obligation = principal h ∧ h.suit.obligation = principal h := by
  obtain ⟨⟨p,_,_,_,same,_,_,interest,_⟩,a,_,_,_,_,cover,_,s,_⟩ := ok
  have b : h.actor = (principal h).creditor := by
    rw [same] at interest
    exact a.trans interest.2.2.2.2.1
  have q : h.file.terms.byParty = (principal h).creditor :=
    (beq_iff_eq ..).mp ((Bool.and_eq_true ..).mp p).2
  have t : h.title.obligation = (Intent.live h.file).breach.debt := cover.1
  rw [same] at t
  exact ⟨b,q.trans b.symm,t,s⟩


theorem singleFine (h) (ok : Valid h) (base : Nat) :
    Forfeit.due h.title.chosen.tariff ⟨true,base⟩ = 10000 * charge h := by
  have f : h.title.chosen.tariff = ⟨charge h,0,none⟩ :=
    congrArg Obligations.Penalty.Selected.tariff ok.2.2.2.1
  rw [f]
  simp [Forfeit.due,Forfeit.uncapped]

def signedFor (h : Case) :=
  h.vote == Evidence.yes && h.debtorAgrees &&
  Forfeit.matchesBreach h.trigger h.file.entry.incident.kind h.delay &&
  h.episode.all (· == event h)

def Agreement (h : Case) :=
  h.vote = .yes ∧ h.debtorAgrees = true ∧
  Forfeit.Kind h.trigger h.file.entry.incident.kind h.delay ∧
  ∀ m, h.episode = some m → m = event h

theorem signed_iff (h) : signedFor h = true ↔ Agreement h := by
  cases m : h.episode <;> simp [signedFor,Agreement,Forfeit.kind,m,Option.all,and_assoc]

structure Outcome where
  damages : Nat
  fine : Nat
  inKind : Bool
  by400 : Bool
  by401 : Bool
  deriving DecidableEq, Repr




def conclude (h : Case) (r : Reach) (p : Nature.Policy) (n : Nat) : Outcome :=
  let x := h.file
  let use := signedFor h
  let pre := void401 x.entry x.terms
  let loss := if use && h.losses then n else original h
  let fine := if use && h.penalty.isSome && x.terms.intent && !pre &&
        !x.terms.otherBar && !h.fineBar then min (charge h) (h.penalty.getD 0) else charge h
  ⟨loss,fine,Nature.admits p h.suit x.cut,
    use && h.losses && void400 r x.entry x.statute x.terms,
    use && (h.losses || h.penalty.isSome) && pre⟩

def evaluate (h : Case) (r : Reach) (v : Intent.Severance) (p : Nature.Policy) :=
  if ready h then (assessLoss h.file r v).map (conclude h r p) else none



def Later (h : Case) :=
  (event h).earlier h.file.terms.signed = true ∧
  h.file.terms.intent = true ∧ h.file.terms.otherBar = false

def MayLimitLoss (h : Case) := Agreement h ∧ h.losses = true ∧ Later h
def MayLimitFine (h : Case) := Agreement h ∧ h.penalty.isSome = true ∧ Later h ∧ h.fineBar = false

def Prior400 (h : Case) (r : Reach) :=
  let x := h.file
  Agreement h ∧ h.losses = true ∧ before x.entry x.terms = true ∧
    protectedAmount x.entry x.statute = true ∧ evades (selected x.entry x.statute) x.terms = true ∧
    (x.terms.consumer = true ∨ r = .author ∧ x.terms.adhesion = true)
def Prior401 (h : Case) :=
  Agreement h ∧ (h.losses = true ∨ h.penalty.isSome = true) ∧
    h.file.terms.signed.earlier (event h) = true ∧ h.file.terms.intent = true



def Amount (allowed : Prop) (old cap n : Nat) :=
  (allowed ∧ n ≤ old ∧ n ≤ cap ∧ (n = old ∨ n = cap)) ∨ (¬allowed ∧ n = old)

def Permitted (h : Case) (r : Reach) (p : Nature.Policy) (o : Outcome) :=
  Valid h ∧ Amount (MayLimitLoss h) (original h) h.file.terms.cap o.damages ∧
  Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) o.fine ∧
  (o.inKind = true ↔ Nature.Eligible p h.suit h.file.cut) ∧
  (o.by400 = true ↔ Prior400 h r) ∧ (o.by401 = true ↔ Prior401 h)

theorem amount_iff (P : Prop) (b : Bool) (old cap n : Nat) (hb : b = true ↔ P) :
    Amount P old cap n ↔ (if b then min old cap else old) = n := by
  cases b <;> simp [Amount,← hb] <;> omega

theorem mark (x y : Bool) (P : Prop) (hx : x = true ↔ P) :
    (y = true ↔ P) ↔ x = y := by
  rw [← hx]
  cases x <;> cases y <;> decide

def projected (h : Case) :=
  if laterTerm h.file then min (original h) h.file.terms.cap else original h

theorem computed (h r v p o) : evaluate h r v p = some o ↔
    Valid h ∧ conclude h r p (projected h) = o := by
  cases g : ready h with
  | false => simp [evaluate,g,Valid,← linked_iff]
  | true =>
    simp [evaluate,g,Option.map_eq_some',loss_iff,Valid,← linked_iff,projected,original,and_assoc]

theorem order (h) (ok : Valid h) :
    (h.file.terms.signed.earlier (event h) = false ↔
      (event h).earlier h.file.terms.signed = true) := by
  have ne : h.file.terms.signed ≠ event h := ok.1.2.2.1
  rcases Moment.total h.file.terms.signed (event h) with a|a|a
  · rw [a, Moment.before_iff]
    rw [Moment.before_iff] at a
    simp
    omega
  · contradiction
  rw [a,← Bool.not_eq_true,Moment.before_iff]
  rw [Moment.before_iff] at a
  simp
  omega

theorem lossAmount (h) (n : Nat) :
    Amount (MayLimitLoss h) (original h) h.file.terms.cap n ↔
    (if signedFor h && h.losses then projected h else original h) = n := by
  rw [amount_iff _ (signedFor h && h.losses && laterTerm h.file) _ _ _ (by
    simp [MayLimitLoss,Later,laterTerm,event,signed_iff,and_assoc])]
  cases signedFor h && h.losses <;> simp [projected]

theorem fineAmount (h) (ok : Valid h) (n : Nat) :
    Amount (MayLimitFine h) (charge h) (h.penalty.getD 0) n ↔
    (if signedFor h && h.penalty.isSome && h.file.terms.intent &&
        !void401 h.file.entry h.file.terms && !h.file.terms.otherBar && !h.fineBar
      then min (charge h) (h.penalty.getD 0) else charge h) = n := by
  apply amount_iff
  have z := order h ok
  unfold event at z
  simp only [MayLimitFine,Later,event,Bool.and_eq_true,Bool.not_eq_true',
    signed_iff,void401,ok.1.1,true_and]
  cases h.file.terms.intent <;> simp [z,and_assoc,and_comm,and_left_comm]

theorem design (h r p o) (ok : Valid h) :
    Permitted h r p o ↔ conclude h r p (projected h) = o := by
  have b : (signedFor h && h.losses && void400 r h.file.entry h.file.statute h.file.terms)
      = true ↔ Prior400 h r := by simp [Prior400,status,signed_iff,and_assoc]
  have c : (signedFor h && (h.losses || h.penalty.isSome) && void401 h.file.entry h.file.terms)
      = true ↔ Prior401 h := by
    simp [Prior401,signed_iff,void401,ok.1.1,event,and_assoc]
  cases o
  simp only [Permitted,ok,true_and,lossAmount,fineAmount h ok,
    mark _ _ _ (Nature.admits_iff p h.suit h.file.cut),mark _ _ _ b,mark _ _ _ c,
    conclude,Outcome.mk.injEq]


theorem evaluate_iff (h r v p o) : evaluate h r v p = some o ↔ Permitted h r p o := by
  rw [computed]
  exact ⟨fun ⟨ok,e⟩ => (design _ _ _ _ ok).mpr e,
         fun a => ⟨a.1,(design _ _ _ _ a.1).mp a⟩⟩

theorem exists_iff (h r v p) : (∃ o, evaluate h r v p = some o) ↔ Valid h := by
  simp only [computed]
  exact ⟨fun ⟨_,ok,_⟩ => ok,fun ok => ⟨_,ok,rfl⟩⟩

theorem noOrder (h r v p) (tie : h.file.terms.signed = event h) :
    evaluate h r v p = none := by
  simp [evaluate,coincident h.file r v tie]

end Dogma.Redress.Cap.Relieve
