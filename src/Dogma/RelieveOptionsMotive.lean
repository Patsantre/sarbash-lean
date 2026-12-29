import Dogma.RelieveOptionsCase




set_option autoImplicit false
namespace Dogma.Redress.Cap.Relieve

theorem amountFacts {P : Prop} {old cap n : Nat} (a : Amount P old cap n) :
    n ≤ old ∧ (n < old ↔ P ∧ cap < old) ∧
    (n = 0 ↔ old = 0 ∨ P ∧ cap = 0) := by
  rcases a with ⟨hp,l,u,k⟩|⟨hp,e⟩ <;> simp [hp] <;> omega

theorem reduced_iff {h r v p o} (a : evaluate h r v p = some o) :
    (o.damages < original h ↔ MayLimitLoss h ∧ h.file.terms.cap < original h) ∧
    (o.fine < charge h ↔ MayLimitFine h ∧ h.penalty.getD 0 < charge h) := by
  obtain ⟨_,d,f,_⟩ := (evaluate_iff ..).mp a
  exact ⟨(amountFacts d).2.1,(amountFacts f).2.1⟩

def Waiver (h : Case) :=
  Agreement h ∧ Later h ∧ h.losses = true ∧ h.file.terms.cap = 0 ∧
    h.penalty = some 0 ∧ h.fineBar = false



theorem waiver_iff {h r v p o} (a : evaluate h r v p = some o) (pos : 0 < original h) :
    o.damages = 0 ∧ o.fine = 0 ↔ Waiver h := by
  obtain ⟨ok,d,f,_⟩ := (evaluate_iff ..).mp a
  have q : 0 < charge h := ok.2.2.2.2.1
  rw [(amountFacts d).2.2,(amountFacts f).2.2]
  cases z : h.penalty <;>
    simp [MayLimitLoss,MayLimitFine,Waiver,z,Nat.ne_of_gt pos,Nat.ne_of_gt q,
      and_assoc,and_comm,and_left_comm]

theorem noRelief {h r v p o} (a : evaluate h r v p = some o)
    (stop : ¬Agreement h ∨ ¬Later h) :
    o.damages = original h ∧ o.fine = charge h := by
  obtain ⟨_,d,f,_⟩ := (evaluate_iff ..).mp a
  have k : ¬MayLimitLoss h := fun m => stop.elim (· m.1) (· m.2.2)
  have j : ¬MayLimitFine h := fun m => stop.elim (· m.1) (· m.2.2.1)
  exact ⟨(d.resolve_left (fun t => k t.1)).2, (f.resolve_left (fun t => j t.1)).2⟩

theorem prior {h r v p o} (a : evaluate h r v p = some o)
    (early : h.file.terms.signed.earlier (event h) = true) :
    o.damages = original h ∧ o.fine = charge h := by
  have k := (order h ((evaluate_iff ..).mp a).1).mpr
  exact noRelief a (.inr (fun u => Bool.noConfusion (early.symm.trans (k u.1))))

theorem nature_iff {h r v p o} (a : evaluate h r v p = some o) :
    o.inKind = true ↔ Nature.Eligible p h.suit h.file.cut :=
  ((evaluate_iff ..).mp a).2.2.2.1



theorem directPerformance {h r v p o} (a : evaluate h r v p = some o)
    (possible : o.inKind = true) :
    ∃ e : Item Delivery, e.time = h.file.cut ∧ Qualifies (principal h) e ∧
      (balance (principal h) h.file.cut [e]).openAmount = 0 := by
  have ok := ((evaluate_iff ..).mp a).1
  have eq := (sameVictim h ok).2.2.2
  have act := ((nature_iff a).mp possible).2.2.2.1
  rw [eq] at act
  obtain ⟨_,_,_,_,_,_,_,_,_,debt,_⟩ := ok.1
  have n : 0 < (principal h).units :=
    (decide_eq_true_eq ..).mp ((Bool.and_eq_true ..).mp debt).2
  let b := principal h
  let e : Item Delivery := ⟨0,b.deal,h.file.cut,⟨b.key,b.debtor,b.creditor,b.object,b.units⟩⟩
  have proper : Qualifies b e := ⟨rfl,rfl,⟨rfl,rfl,act,rfl,rfl⟩,n⟩
  have date : e.time.through h.file.cut = true := by simp [e,Moment.through]
  refine ⟨e,rfl,proper,?_⟩
  change (balance b h.file.cut [e]).openAmount = 0
  simp [balance,settle,volume,(direct_iff b e).mpr proper,date,show e.what.units = b.units from rfl]



def occurredByChoice (h : Case) := h.file.loss.atTime.through h.file.terms.signed

theorem chronology (h) (ok : Valid h) :
    (event h).through h.file.loss.atTime = true ∧ h.file.loss.atTime.through h.file.cut = true ∧
    (occurredByChoice h = true → (event h).earlier h.file.terms.signed = true) := by
  obtain ⟨_,_,_,_,same,_,_,interest,_⟩ := ok.1
  rw [same] at interest
  obtain ⟨start,finish⟩ := (Bool.and_eq_true ..).mp interest.2.1
  refine ⟨start,finish,?_⟩
  intro seen
  rw [← order h ok,← Bool.not_eq_true]
  unfold occurredByChoice at seen
  unfold event
  simp only [Moment.through_iff,Moment.before_iff] at start seen ⊢
  omega



theorem retain (h r v p) (ok : Valid h) :
    evaluate {h with vote := .no} r v p =
      some ⟨original h,charge h,Nature.admits p h.suit h.file.cut,false,false⟩ := by
  rw [computed]
  obtain ⟨f,a,_,rest⟩ := ok
  exact ⟨⟨f,a,.inr rfl,rest⟩,rfl⟩

theorem choice {h r v p o} (a : evaluate h r v p = some o) :
    evaluate {h with vote := .no} r v p =
      some ⟨original h,charge h,o.inKind,false,false⟩ ∧
    o.damages ≤ original h ∧ o.fine ≤ charge h ∧
    (o.damages < original h ∨ o.fine < charge h → h.vote = .yes ∧
       h.actor = (principal h).creditor ∧ (event h).earlier h.file.terms.signed = true) := by
  obtain ⟨ok,d,f,k,_⟩ := (evaluate_iff ..).mp a
  have m := (mark _ _ _ (Nature.admits_iff ..)).mp k
  refine ⟨by rw [retain _ _ _ _ ok,m], (amountFacts d).1, (amountFacts f).1, ?_⟩
  rintro (u|u)
  · have t := ((reduced_iff a).1.mp u).1
    exact ⟨t.1.1,(sameVictim _ ok).1,t.2.2.1⟩
  · have t := ((reduced_iff a).2.mp u).1
    exact ⟨t.1.1,(sameVictim _ ok).1,t.2.2.1.1⟩



theorem discharge_iff (h r v p) (pos : 0 < original h) :
    (∃ o, evaluate h r v p = some o ∧ o.damages = 0 ∧ o.fine = 0) ↔ Valid h ∧ Waiver h := by
  constructor
  · rintro ⟨o,a,w⟩
    exact ⟨((evaluate_iff ..).mp a).1,(waiver_iff a pos).mp w⟩
  rintro ⟨ok,w⟩
  obtain ⟨o,a⟩ := (exists_iff h r v p).mpr ok
  exact ⟨o,a,(waiver_iff a pos).mpr w⟩

def redated (h : Case) (t : Moment) :=
  {h with file := {h.file with terms := {h.file.terms with signed := t}}}

theorem changeDate (h t) (ok : Valid h) (seen : Moment.through t h.file.cut = true)
    (ne : t ≠ event h) : Valid (redated h t) := by
  obtain ⟨⟨a,_,_,rest⟩,k⟩ := ok
  exact ⟨⟨a,seen,ne,rest⟩,k⟩



def Both (h : Case) (k : Nat) :=
  Agreement h ∧ h.losses = true ∧ h.penalty = some k ∧ h.file.terms.intent = true ∧
    h.file.terms.otherBar = false ∧ h.fineBar = false

theorem movePast {h r v p o} (a : evaluate h r v p = some o)
    (early : h.file.terms.signed.earlier (event h) = true)
    {k} (both : Both h k) {t} (late : (event h).earlier t = true)
    (seen : t.through h.file.cut = true) :
    o.damages = original h ∧ o.fine = charge h ∧ o.by401 = true ∧
    evaluate (redated h t) r v p = some
      ⟨min o.damages h.file.terms.cap,min o.fine k,o.inKind,false,false⟩ := by
  obtain ⟨ok,_,_,nat,_,bar⟩ := (evaluate_iff ..).mp a
  obtain ⟨d,f⟩ := prior a early
  obtain ⟨ag,l,c,i,b,j⟩ := both
  refine ⟨d,f,bar.mpr ⟨ag,.inl l,early,i⟩,?_⟩
  have ne : t ≠ event h := by
    intro eq
    rw [eq,Moment.before_iff] at late
    omega
  have ok' := changeDate h t ok seen ne
  have neg := (order _ ok').mpr late
  have u : signedFor (redated h t) = true := (signed_iff ..).mpr ag
  have m := (mark _ _ _ (Nature.admits_iff ..)).mp nat
  change t.earlier (event h) = false at neg
  rw [computed]
  refine ⟨ok',?_⟩
  simp only [conclude,u]
  unfold event at neg late
  simp [projected,redated,laterTerm,void400,before,void401,original,charge,
    d,f,l,c,i,b,j,neg,late,m]




def Reaches (d f g : Nat) := g ≤ d ∨ g ≤ f



theorem lostRange (d f cap k g : Nat) :
    Reaches d f g ∧ ¬Reaches (min d cap) (min f k) g ↔
    max (min d cap) (min f k) < g ∧ g ≤ max d f := by
  unfold Reaches
  omega




theorem lostProtection {h r v p o} (a : evaluate h r v p = some o)
    (early : h.file.terms.signed.earlier (event h) = true)
    (both : Both h 0) (zero : h.file.terms.cap = 0) (only : o.by400 = false) :
    o.by401 = true ∧ ¬Prior400 h r ∧
    ∀ g, (Reaches o.damages o.fine g ∧
      ¬Reaches (min o.damages h.file.terms.cap) (min o.fine 0) g) ↔
      0 < g ∧ g ≤ max (original h) (charge h) := by
  obtain ⟨_,_,_,_,bar,ban⟩ := (evaluate_iff ..).mp a
  obtain ⟨d,f⟩ := prior a early
  obtain ⟨ag,l,_,i,_⟩ := both
  refine ⟨ban.mpr ⟨ag,.inl l,early,i⟩,fun q => ?_,?_⟩
  · exact Bool.noConfusion (only.symm.trans (bar.mpr q))
  · intro g
    rw [lostRange,d,f,zero]
    simp




def termsFor (h : Case) (d f : Nat) :=
  {h with
    losses := true,penalty := some f,
    file := {h.file with terms := {h.file.terms with cap := d}}}

def Available (h : Case) (r : Reach) (v : Intent.Severance) (p : Nature.Policy) (x y : Nat) :=
  ∃ d f o, evaluate (termsFor h d f) r v p = some o ∧ o.damages = x ∧ o.fine = y




theorem options_iff (h r v p x y) (ok : Valid h) (ag : Agreement h)
    (intent : h.file.terms.intent = true) (free : h.file.terms.otherBar = false)
    (clear : h.fineBar = false) :
    Available h r v p x y ↔
      (h.file.terms.signed.earlier (event h) = true ∧ x = original h ∧ y = charge h) ∨
      ((event h).earlier h.file.terms.signed = true ∧ x ≤ original h ∧ y ≤ charge h) := by
  have valid (d f) : Valid (termsFor h d f) := ok
  constructor
  · rintro ⟨d,f,o,a,rfl,rfl⟩
    cases t : h.file.terms.signed.earlier (event h) with
    | true => exact .inl ⟨rfl,prior (h := termsFor h d f) a t⟩
    | false =>
      obtain ⟨_,u,w,_⟩ := choice a
      exact .inr ⟨(order h ok).mp t,u,w⟩
  obtain ⟨o,a⟩ := (exists_iff _ r v p).mpr (valid x y)
  refine fun w => ⟨x,y,o,a,?_⟩
  rcases w with ⟨t,rfl,rfl⟩|⟨t,l,k⟩
  · exact prior (h := termsFor h (original h) (charge h)) a t
  have later : Later (termsFor h x y) := ⟨t,intent,free⟩
  have loss : MayLimitLoss (termsFor h x y) := ⟨ag,rfl,later⟩
  have fee : MayLimitFine (termsFor h x y) := ⟨ag,rfl,later,clear⟩
  obtain ⟨_,d,f,_⟩ := (evaluate_iff ..).mp a
  change Amount _ (original h) x o.damages at d
  change Amount _ (charge h) y o.fine at f
  obtain ⟨_,_,md,ed⟩ := d.resolve_right (fun z => z.1 loss)
  obtain ⟨_,_,mf,ef⟩ := f.resolve_right (fun z => z.1 fee)
  omega

end Dogma.Redress.Cap.Relieve
