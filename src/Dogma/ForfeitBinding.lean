import Dogma.ForfeitForms
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Dogma.Forfeit.Law.File
open Writing (Reading)



structure Page where
  view : Reading
  papers : Terms
  calendar : Redress.Delay.Calendar
  incident : Day
  asOf : Moment
  deriving DecidableEq

structure Ticket where
  page : Page
  ground : Row
  title : Title
  deriving DecidableEq




def debts (x : Page) :=
  x.calendar.debt :: x.incident.file.breach.debt ::
    (x.calendar.barriers.map Redress.Delay.Span.debt ++ x.papers.law.toList.map Statute.subject ++
    ((x.papers.draft.toList.bind Writing.Offer.subject).map Prod.fst))

def coherent (x : Page) :=
  (debts x).all fun a => (debts x).all fun b =>
    decide (a.deal=b.deal → a.key=b.key → a=b)

theorem identified (x) : coherent x=true ↔
    ∀ a ∈ debts x, ∀ b ∈ debts x, a.deal=b.deal → a.key=b.key → a=b := by
  simp only [coherent,List.all_eq_true,decide_eq_true_eq]

theorem obstacle (x : Page) (g : Redress.Delay.Span) (ok : coherent x=true)
    (mem : g ∈ x.calendar.barriers) (same : g.debt.deal=x.calendar.debt.deal)
    (key : g.debt.key=x.calendar.debt.key) : g.debt=x.calendar.debt := by
  have inBook : g.debt ∈ debts x := by
    simp only [debts,List.mem_cons]
    apply Or.inr;apply Or.inr
    apply List.mem_append_of_mem_left;apply List.mem_append_of_mem_left
    exact List.mem_map.mpr ⟨g,mem,rfl⟩
  exact (identified x).mp ok _ inBook _ (List.mem_cons_self ..) same key

def interval (g : Redress.Delay.Span) :=
  g.part.fits g.debt.units && g.start.earlier g.finish

def fits (x : Page) :=
  let p := x.incident
  let c := x.calendar
  p.file.breach.debt==c.debt && p.file.breach.kind==Redress.Breach.missing &&
    p.late && p.base==(units c p.file.breach.event).length && p.base != 0 &&
    c.stops.all (fun pair => pair.1.fits c.debt.units) && c.debt.conduct==Mode.doAct && coherent x &&
    c.barriers.all interval

def Measured (x : Page) : Prop :=
  let p := x.incident
  let c := x.calendar
  p.file.breach.debt=c.debt ∧ p.file.breach.kind=.missing ∧
    p.late=true ∧ p.base=(units c p.file.breach.event).length ∧ p.base≠0 ∧
    (∀ pair ∈ c.stops, pair.1.fits c.debt.units=true) ∧ c.debt.conduct=.doAct ∧
    (∀ a ∈ debts x, ∀ b ∈ debts x, a.deal=b.deal → a.key=b.key → a=b) ∧
    (∀ g ∈ c.barriers, g.part.fits g.debt.units=true ∧ g.start.earlier g.finish=true)

theorem fits_iff (x) : fits x=true ↔ Measured x := by
  simp [fits,Measured,List.all_eq_true,and_assoc,identified,interval]

theorem original (x : Page) (h : Measured x) :
    daily x.calendar x.incident.file x.incident.file.breach.event=x.incident ∧
    observed x.incident.late x.incident.file.breach.kind=some .delay := by
  obtain ⟨v,s,c,⟨⟨i,a⟩,n,l⟩,t⟩ := x
  simp only [Measured] at h
  obtain ⟨b,g,w,q,non,_⟩ := h
  obtain ⟨d,e,k⟩ := a
  simp only at b g q
  simp [daily,← q,non,← b,g,w,observed]

def eligible (x : Page) (a : Row) :=
  let s := x.papers
  endPrice x.incident.file.breach.debt .delay s.active s.untilDay s.coin a.quote

def present (x : Page) (r : Row) := do
  let a ← eligible x r
  if applies a x.incident x.asOf then some (Ticket.mk x r a) else none

def priceable (x : Page) (k : Ticket) :=
  k.title.chosen.tariff.dailyBps==0 || x.calendar.debt.object==Object.money x.papers.coin

def menu (x : Page) :=
  if fits x then ((results x.view x.papers x.incident).filterMap (present x)).filter (priceable x)
  else []

def EarnedRate (x : Page) (k : Ticket) :=
  let s := x.papers
  let p := x.incident
  k.page=x ∧ Measured x ∧
    k.ground ∈ results x.view s p ∧
    (∃ z, k.ground.quote=.chosen z ∧
      k.title=⟨p.file.breach.debt,.delay,s.active,s.untilDay,.money s.coin,z⟩) ∧
    (k.title.chosen.tariff.dailyBps=0 ∨ x.calendar.debt.object=.money s.coin) ∧
    Covered k.title p x.asOf

theorem printed (x r k) :
    present x r=some k ↔ k.page=x ∧ k.ground=r ∧ eligible x r=some k.title ∧
      Covered k.title x.incident x.asOf := by
  rw [←applies_iff]
  cases k with
  | mk y s a =>
    cases h : eligible x r with
    | none => simp [present,h]
    | some b =>
      cases p : applies b x.incident x.asOf <;>
        simp [present,h,p,eq_comm (a:=x),eq_comm (a:=r),eq_comm (a:=b)] <;>
        intro _ _ ha <;> subst a <;> exact p

theorem exactMenu (x k) : k ∈ menu x ↔ EarnedRate x k := by
  unfold menu
  split
  · next h =>
    have f := (fits_iff ..).mp h
    simp only [List.mem_filter,priceable,Bool.or_eq_true,beq_iff_eq,mapped,printed,eligible,titled,EarnedRate,f,true_and]
    constructor
    · rintro ⟨⟨r,e,t,j,q,p⟩,z⟩;subst r;exact ⟨t,e,q,z,p⟩
    rintro ⟨t,e,q,z,p⟩; exact ⟨⟨_,e,t,rfl,q,p⟩,z⟩
  · next h => simp [EarnedRate,mt (fits_iff x).mpr h]

def ledger (k : Ticket) : History :=
  let x := k.page
  ⟨k.title,x.incident.file.breach.event.day,x.asOf,.business,.text,fun _ => x.incident⟩



def amounts (x : Page) (k : Ticket) :=
  if k ∈ menu x then paths (ledger k) [fun _ => false,fun _ => true] 1 else []

theorem alternativesFor (x k z) : z ∈ amounts x k ↔
    EarnedRate x k ∧
    ∃ b ∈ (Redress.Fault.liable (Redress.Fault.resolve .business .text x.incident.file x.asOf)).options,
      (if b then k.title.chosen.tariff.scaledAt x.incident.base else 0)=z := by
  rw [←exactMenu]
  by_cases h : k ∈ menu x
  · obtain ⟨r,_,_,_,_,q⟩ := (exactMenu ..).mp h
    have hf := (applies_iff ..).mpr q
    have he : x.incident.file.breach.event.through x.asOf=true := (Bool.and_eq_true _ _ |>.mp q.2.1).2
    simp only [amounts,h,if_true,true_and,paths_iff,List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro ⟨w,(rfl|rfl),e,g⟩
      · refine ⟨false,?_,g⟩
        simpa [ledger,status,r,hf] using (e (ledger k).start (Nat.le_refl _) (Nat.lt_succ_self _)).2.2
      · refine ⟨true,?_,?_⟩
        · simpa [ledger,status,r,hf] using (e (ledger k).start (Nat.le_refl _) (Nat.lt_succ_self _)).2.2
        simpa [ledger,totals,due,line,r] using g
    rintro ⟨b,e,g⟩
    refine ⟨fun _ => b,by cases b <;> simp,?_,?_⟩
    · intro d lo hi
      have eq : d=(ledger k).start := by omega
      subst d
      simpa [ledger,status,r,hf,he] using e
    cases b <;> simp_all only [ledger,due,totals,line] <;> simpa [r] using g
  simp [amounts,h]
end Dogma.Forfeit.Law.File
