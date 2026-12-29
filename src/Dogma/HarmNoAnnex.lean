import Dogma.HarmBeforeBook



set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Guarantee.Harm.Before.Presentation

def bare (p : Packet) (l : Link) :=
  p.f.main.inventoryKnown && p.f.main.annexes.isEmpty && p.marks.isEmpty &&
  p.baseless != .conflict && l.demandCause != .conflict &&
  (l.paperCause==.no || l.paperCause==.unknown) &&
  ((p.baseless==.yes && l.demandCause==.yes) || p.baseless==.no || l.demandCause==.no)
def settled (p : Packet) (l : Link) := resolved p l || bare p l

theorem noPaper (p : Packet) (l : Link) (nil : p.f.main.annexes=[]) :
    paper p l.kind=.conflict ∧
    (Causal p l ↔ p.baseless=.yes ∧ l.demandCause=.yes) ∧
    settled p l=bare p l := by
  have notThere : paper p l.kind=.conflict := by simp [paper,addressed,nil]
  exact ⟨notThere,by simp [Causal,notThere],by simp [settled,resolved,notThere]⟩

theorem choice (p l) : settled p l=true ↔
    resolved p l=true ∨
    p.f.main.inventoryKnown=true ∧ p.f.main.annexes=[] ∧ p.marks=[] ∧
    p.baseless≠.conflict ∧ l.demandCause≠.conflict ∧
    (l.paperCause=.no ∨ l.paperCause=.unknown) ∧
    ((p.baseless=.yes ∧ l.demandCause=.yes) ∨ p.baseless=.no ∨ l.demandCause=.no) := by
  have empty {α : Type} (xs : List α) : xs.isEmpty=true ↔ xs=[] := by cases xs <;> simp [List.isEmpty]
  simp [settled,bare,and_assoc,or_assoc,empty]

def recorded (p : Packet) (e : Expense) :=
  let a := roles p
  let l := e.link
  filed p && (text p).object==.money e.currency &&
    (e.who==a.issuer || e.who==a.principal) && e.outlay.event != a.request &&
    l.doc==a.doc && l.claim==a.request && l.byWhom==a.named &&
    l.event==e.outlay.event && l.payer==e.who &&
    received p e.outlay.spent && e.outlay.spent.through e.outlay.known &&
    e.outlay.known.through p.cut && (e.restores==.yes || e.restores==.no) &&
    settled p l

def Record (p : Packet) (e : Expense) :=
  filed p=true ∧ (text p).object=.money e.currency ∧
  (e.who=(roles p).issuer ∨ e.who=(roles p).principal) ∧ e.outlay.event≠p.f.main.demand ∧
  e.link.doc=(text p).id ∧ e.link.claim=p.f.main.demand ∧
  e.link.byWhom=(text p).parties.named ∧ e.link.event=e.outlay.event ∧
  e.link.payer=e.who ∧
  (∃ u, Review.arrived p.f=some u ∧ (Review.point u).earlier e.outlay.spent=true) ∧
  e.outlay.spent.through e.outlay.known=true ∧ e.outlay.known.through p.cut=true ∧
  (e.restores=.yes ∨ e.restores=.no) ∧ settled p e.link=true

theorem recorded_iff (p e) : recorded p e=true ↔ Record p e := by
  simp [recorded,Record,received_iff,roles,and_assoc]



def establish (p : Packet) (e : Expense) : Option Nat :=
  if recorded p e then some (ceiling p e) else none

theorem shares_iff (p e a b) (r : Record p e) (s : shifted p e=true) :
    (shares p e).bank=a ∧ (shares p e).applicant=b ↔ Allocation p e a b := by
  have who := r.2.2.1
  have sep : (roles p).principal≠(roles p).issuer := by
    have t := ((filed_iff p).mp r.1).2.1
    simp [three] at t
    exact t.1.2
  have m := moved_bound p e s
  unfold extra at m
  unfold Allocation shares
  rcases (amount_iff p e _).mp rfl with ⟨q,h⟩|⟨q,h⟩
  · rcases who with w|w
    · have ne := Ne.symm sep
      simp [q,w,ne,h]
      omega
    · simp [q,w,sep,h]
      omega
  · simp [q,h,eq_comm]

def accounted (p : Packet) (e : Expense) :=
  recorded p e && shifted p e &&
  decide (e.priorBank≤(shares p e).bank ∧ e.priorPrincipal≤(shares p e).applicant)

def award (p : Packet) (e : Expense) :=
  if accounted p e then some (rest p e) else none

def Entitled (p : Packet) (e : Expense) (z : Split) :=
  Record p e ∧ (∀ r, e.shift=some r → transfer p e r=true) ∧ z.borrowing=0 ∧
  Allocation p e (z.bank+e.priorBank) (z.applicant+e.priorPrincipal)

theorem award_iff (p e z) : award p e=some z ↔ Entitled p e z := by
  simp only [award,accounted,Bool.and_eq_true,decide_eq_true_eq,Entitled,← shifted_iff,← recorded_iff]
  by_cases r : recorded p e=true
  · by_cases s : shifted p e=true
    · rw [← shares_iff p e _ _ ((recorded_iff ..).mp r) s]
      cases z
      simp [r,s,rest]
      omega
    · simp [s]
  · simp [r]

theorem once (p e z) (h : award p e=some z) :
    establish p e=some (z.bank+z.applicant+e.priorBank+e.priorPrincipal) ∧
    z.bank+z.applicant+e.priorBank+e.priorPrincipal≤Dogma.Injury.Value.charge (real e) := by
  obtain ⟨r,s,_,a⟩ := (award_iff ..).mp h
  obtain ⟨b,c⟩ := (shares_iff p e _ _ r ((shifted_iff ..).mpr s)).mpr a
  have w := division p e
  have l := real_bound p e
  simp only [establish,(recorded_iff ..).mpr r,if_true,Option.some.injEq]
  omega

theorem keep {p e z} (h : Before.award p e=some z) : award p e=some z := by
  obtain ⟨k,f,q,w⟩ := (Before.award_iff ..).mp h
  obtain ⟨a,b,c,d,g,i,j,l,m,n,r,t,u,v⟩ := k
  exact (award_iff ..).mpr ⟨⟨a,b,c,d,g,i,j,l,m,n,r,t,u,(choice ..).mpr (.inl v)⟩,f,q,w⟩

theorem positive (p e z) (h : award p e=some z) (nil : p.f.main.annexes=[]) :
    0<z.bank+z.applicant+e.priorBank+e.priorPrincipal ↔
    e.ordinary<e.outlay.money ∧ e.restores=.yes ∧ p.baseless=.yes ∧ e.link.demandCause=.yes := by
  have n := (once _ _ _ h).1
  rw [establish,if_pos ((recorded_iff ..).mpr ((award_iff ..).mp h).1)] at n
  rw [←Option.some.inj n,positive_iff]
  simp [(noPaper p e.link nil).1]
end Dogma.Guarantee.Harm.Before.Presentation
