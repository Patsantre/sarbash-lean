import Dogma.LaterBargainAccess






set_option autoImplicit false
namespace Dogma.Redress.Cap.LaterBargain
open Agreement (Answer Register Report Facts Complete Ban Lower Personal Free Blocks)
open Guarantee.Ceiling (Blame)

structure Reading where
  register : Register
  reach : Reach
  severance : Intent.Severance
  risk : Intent.Unproved

def legal (p : Reading) (f : Intent.File) :=
  Agreement.evaluate f p.register p.reach p.severance p.risk

def Ordered (x : Trial) :=
  x.first.earlier x.event = true ∧ x.event.earlier x.later = true

theorem inside_day (x : Trial) (a : x.first.day = x.event.day)
    (b : x.later.day = x.event.day) :
    Ordered x ↔ x.first.pos < x.event.pos ∧ x.event.pos < x.later.pos := by
  simp [Ordered,Moment.before_iff,a,b]

theorem coincident (p : Reading) (f : Intent.File)
    (h : f.terms.signed = f.entry.incident.event) : legal p f = [] := by
  simp [legal,Agreement.evaluate,Intent.views,Intent.agrees,Agreement.prepared,h]

def pairs (x : Trial) (p : Reading) : List (Answer × Answer) :=
  if x.first.earlier x.event && x.event.earlier x.later then
    (legal p x.file).bind fun a =>
      ((legal p x.second).filter fun b =>
        a.finding.evidence == b.finding.evidence &&
        a.finding.intentionalBranch == b.finding.intentionalBranch).map fun b => (a,b)
  else []

def Linked (x : Trial) (p : Reading) (a b : Answer) :=
  Ordered x ∧ Report x.file p.register p.reach p.severance p.risk a ∧
  Report x.second p.register p.reach p.severance p.risk b ∧
  a.finding.evidence = b.finding.evidence ∧
  a.finding.intentionalBranch = b.finding.intentionalBranch

theorem pairs_iff (x p a b) : (a,b) ∈ pairs x p ↔ Linked x p a b := by
  unfold pairs
  split
  · next yes =>
    have ord : Ordered x := (Bool.and_eq_true ..).mp yes
    simp only [Joint.collect,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,
      Prod.mk.injEq,legal,Agreement.evaluate_iff,Linked,and_iff_right ord]
    constructor
    · rintro ⟨_,h,_,⟨k,d⟩,rfl,rfl⟩
      exact ⟨h,k,d⟩
    · rintro ⟨h,k,d⟩
      exact ⟨_,h,_,⟨k,d⟩,rfl,rfl⟩
  · next no =>
    have fail : ¬ Ordered x := fun h => no ((Bool.and_eq_true ..).mpr h)
    simp [Linked,fail]


theorem move_facts (x : Trial) (z b j)
    (p : Facts x.file z b j) (after : x.event.earlier x.later = true)
    (cut : x.later.through x.file.cut = true) : Facts x.second z b j := by
  have neq : x.later ≠ x.event := by
    intro same
    rw [same,Moment.before_iff] at after
    omega
  refine ⟨?_,p.2⟩
  have actors := ((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp p.1).1).1
  change (parties x.file.entry.incident.debt x.file.terms && x.later.through x.file.cut &&
    x.later != x.event) = true
  simp [actors,cut,neq]

theorem exists_iff (x p) (b : Blame) (j : Bool) :
    (∃ a d, (a,d) ∈ pairs x p ∧ a.finding.evidence = b ∧ a.finding.intentionalBranch = j) ↔
    Ordered x ∧ Complete p.register ∧ Facts x.file p.risk b j ∧
      x.later.through x.file.cut = true := by
  constructor
  · rintro ⟨a,d,k,rfl,rfl⟩
    obtain ⟨order,u,v,_⟩ := (pairs_iff ..).mp k
    exact ⟨order,u.1,u.2.1,((Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp v.2.1.1).1).2⟩
  · rintro ⟨order,c,h,t⟩
    obtain ⟨a,h₁,f₁,j₁⟩ :=
      (Agreement.exists_iff x.file p.register p.reach p.severance p.risk b j).mpr ⟨c,h⟩
    obtain ⟨d,h₂,f₂,j₂⟩ :=
      (Agreement.exists_iff x.second p.register p.reach p.severance p.risk b j).mpr
        ⟨c,move_facts x _ _ _ h order.2 t⟩
    exact ⟨a,d,(pairs_iff ..).mpr ⟨order,(Agreement.evaluate_iff ..).mp h₁,
      (Agreement.evaluate_iff ..).mp h₂,f₁.trans f₂.symm,j₁.trans j₂.symm⟩,f₁,j₁⟩



theorem preliminary {x p a b} (h : (a,b) ∈ pairs x p) :
    a.reaction = .void ↔ Lower x.file.entry x.file.statute x.file.terms ∧
      (x.file.terms.consumer = true ∨ p.reach = .author ∧ x.file.terms.adhesion = true) := by
  obtain ⟨ord,ha,_⟩ := (pairs_iff ..).mp h
  have ok : effective x.file.entry x.file.terms x.file.cut = true :=
    Agreement.present _ _ _ _ p.register p.severance ha.2.1
  have early : before x.file.entry x.file.terms = true :=
    (Bool.and_eq_true ..).mpr ⟨((Bool.and_eq_true ..).mp ok).2,ord.1⟩
  rw [(Agreement.nullity _ _ _ _ _ _ ((Agreement.evaluate_iff ..).mpr ha)).1,
    Ban,and_iff_right ((Agreement.earlier_iff ..).mp early)]
  rfl



def ClearLater (x : Trial) (p : Reading) (j : Bool) :=
  x.file.terms.otherBar = false ∧
  (∀ u ∈ p.register.rows, ¬ Blocks x.file.entry x.second.terms .damages u) ∧
  (j = true → x.file.terms.intent = true)

theorem subsequent {x p a b} (h : (a,b) ∈ pairs x p) :
    b.reaction = .outside ∧ (b.available = true ↔ ClearLater x p b.finding.intentionalBranch) := by
  obtain ⟨ord,_,hb,_⟩ := (pairs_iff ..).mp h
  have prior : ¬ x.second.terms.signed.earlier x.second.entry.incident.event = true := by
    change ¬ x.later.earlier x.event = true
    have lt := ord.2
    simp only [Moment.before_iff] at lt ⊢
    omega
  have no : ¬ Ban p.reach x.second.entry x.second.statute x.second.terms :=
    fun q => prior q.1.2.2.2.2.2
  have nt : ¬ Agreement.Text401 x.second.entry x.second.terms := fun q => prior q.2.1
  obtain ⟨_,_,v,_,_,f,_⟩ := hb
  constructor
  · have e : b.finding.voidBy400 = false := by
      rw [← Bool.not_eq_true]
      exact mt v.mp no
    rw [Agreement.Answer.reaction,e]
    rfl
  · rw [f,Free]
    simp only [no,nt,not_false_eq_true,true_and,false_implies,and_true]
    rfl



theorem price {x p a b} (h : (a,b) ∈ pairs x p) (i : Information) :
    damage (realized x i) = x.file.loss.units ∧
    a.saving = (if a.available then stake x (realized x i) else 0) ∧
    b.saving = (if b.available then stake x (realized x i) else 0) := by
  obtain ⟨_,ha,hb,_⟩ := (pairs_iff ..).mp h
  have loss : x.file.loss.units = full x.file.entry := ha.2.1.2.2.2.2.1
  obtain ⟨_,_,_,_,l,_,_,_,n⟩ := ha
  obtain ⟨_,_,_,_,l',_,_,_,n'⟩ := hb
  refine ⟨loss.symm,?_,?_⟩
  · rw [Agreement.Answer.saving,l,n]
    change _ = if a.available then Agreement.base x.file - x.file.terms.cap else 0
    cases a.available <;> simp [Agreement.figure] <;> omega
  · rw [Agreement.Answer.saving,l',n']
    change _ = if b.available then Agreement.base x.second - x.second.terms.cap else 0
    cases b.available <;> simp [Agreement.figure] <;> omega



structure Snapshot where
  losses : List Nat
  concessions : List Nat
  netHarm : Evidence
  creditorMenu : List Move
  debtorMenu : List Move
  omit : Bool
  decline : Bool
  keepOriginal : Bool
  creditorExit : Bool
  debtorExit : Bool
  deriving Repr

def snapshot (x : Trial) (i : Information) (m : Market) (t : Moment) : Snapshot :=
  ⟨values x i t damage, values x i t (stake x), outlook x i m t,
   options x m .creditor t, options x m .debtor t,
   can x m .creditor t .omit, can x m .creditor t .decline,keepOriginal x m t,
   stand x i m .creditor t 0, stand x i m .debtor t 0⟩

structure Comparison where
  beforeLaw : Answer
  afterLaw : Answer
  initial : Snapshot
  subsequent : Snapshot
  betterLoss : Bool
  betterConcession : Bool
  deriving Repr

def run (x : Trial) (p : Reading) (i : Information) (m : Market) : List Comparison :=
  (pairs x p).map fun z =>
    ⟨z.1,z.2,snapshot x i m x.first,snapshot x i m x.later,
     learns x i damage,learns x i (stake x)⟩

theorem independent (x p i m) :
    (run x p i m).map (fun r => (r.beforeLaw,r.afterLaw)) = pairs x p := by
  rw [run,List.map_map]
  exact List.map_id _

theorem run_iff (x p i m r) :
    r ∈ run x p i m ↔ Linked x p r.beforeLaw r.afterLaw ∧
      r.initial = snapshot x i m x.first ∧ r.subsequent = snapshot x i m x.later ∧
      r.betterLoss = learns x i damage ∧ r.betterConcession = learns x i (stake x) := by
  rw [run,List.mem_map]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    exact ⟨(pairs_iff ..).mp h,rfl,rfl,rfl,rfl⟩
  · cases r
    simp only
    rintro ⟨h,rfl,rfl,rfl,rfl⟩
    exact ⟨_,(pairs_iff ..).mpr h,rfl⟩





theorem contrast_iff (x p i m) (b : Blame) (j exit : Bool) :
    (∃ r ∈ run x p i m, r.beforeLaw.finding.evidence = b ∧
      r.beforeLaw.finding.intentionalBranch = j ∧
      r.beforeLaw.reaction = .void ∧ r.afterLaw.available = true ∧
      r.initial.creditorExit = false ∧ r.initial.debtorExit = true ∧
      r.betterConcession = true ∧ uncertain x i x.later (stake x) = false ∧
      r.subsequent.creditorExit = exit) ↔
    Ordered x ∧ Complete p.register ∧ Facts x.file p.risk b j ∧
    x.later.through x.file.cut = true ∧
    Lower x.file.entry x.file.statute x.file.terms ∧ Personal p.reach x.file.terms ∧
    ClearLater x p j ∧
    ¬ CanStand x i m .creditor x.first 0 ∧ CanStand x i m .debtor x.first 0 ∧
    (∃ w u, Compatible x i x.first w ∧ Compatible x i x.first u ∧ stake x w ≠ stake x u) ∧
    (∀ w, Compatible x i x.later w → stake x w = stake x (realized x i)) ∧
    (exit = true ↔ CanStand x i m .creditor x.later 0) := by
  have time (o : Ordered x) : x.first.through x.later = true :=
    Bool.or_eq_true .. |>.mpr (Or.inr (Moment.trans o.1 o.2))
  constructor
  · rintro ⟨r,k,ev,intent,ban,free,low,high,gain,known,e⟩
    obtain ⟨link,old,new,_,g⟩ := (run_iff ..).mp k
    have h := (pairs_iff ..).mpr link
    obtain ⟨o,c,f,t⟩ := (exists_iff ..).mp ⟨_,_,h,ev,intent⟩
    obtain ⟨l,s⟩ := (preliminary h).mp ban
    have bj := link.2.2.2.2.symm.trans intent
    rw [old] at low high
    rw [new] at e
    rw [g] at gain
    exact ⟨o,c,f,t,l,s,bj ▸ (subsequent h).2.mp free,
      fun a => Bool.noConfusion (low.symm.trans ((stand_iff ..).mpr a)),
      (stand_iff ..).mp high,
      (uncertain_iff ..).mp ((resolution _ _ _ (time o) known).mp gain),
      (exact_iff ..).mp known,by rw [← e]; exact stand_iff ..⟩
  · rintro ⟨o,c,f,t,l,s,u,low,high,unc,kn,e⟩
    obtain ⟨a,d,h,ev,intent⟩ := (exists_iff x p b j).mpr ⟨o,c,f,t⟩
    have link := (pairs_iff ..).mp h
    have bj := link.2.2.2.2.symm.trans intent
    have known := (exact_iff ..).mpr kn
    have first : stand x i m .creditor x.first 0 = false := by
      rw [← Bool.not_eq_true,stand_iff]
      exact low
    refine ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,ev,intent,(preliminary h).mpr ⟨l,s⟩,
      (subsequent h).2.mpr (bj.symm ▸ u),first,(stand_iff ..).mpr high,
      (resolution _ _ _ (time o) known).mpr ((uncertain_iff ..).mpr unc),known,?_⟩
    exact Bool.eq_iff_iff.mpr ((stand_iff ..).trans e.symm)

end Dogma.Redress.Cap.LaterBargain
