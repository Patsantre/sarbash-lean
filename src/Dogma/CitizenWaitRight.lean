import Dogma.CitizenWait



set_option autoImplicit false
namespace Dogma.Verification.CitizenWait
open Company
open Company.Hold (Step)

def Reply (f : File) (t : Moment) (n : Notice) :=
  n.document = f.g.document ∧ f.g.signed.through n.entry.time = true ∧ Proved f.p t n.entry

def received (f : File) (t : Moment) :=
  (relevant f.g f.notices).any (verified f.p t)

theorem reply_iff (f t) : received f t = true ↔ ∃ n ∈ f.notices, Reply f t n := by
  simp only [received,List.any_eq_true,proof_iff,reference]
  constructor
  · rintro ⟨_,⟨n,m,d,s,rfl⟩,k⟩
    exact ⟨n,m,d,s,k⟩
  · rintro ⟨n,m,d,s,k⟩
    exact ⟨n.entry,⟨n,m,d,s,rfl⟩,k⟩



def withinTerm (f : File) (t : Moment) :=
  f.notices.any fun n =>
    n.document == f.g.document && f.g.signed.through n.entry.time &&
    verified f.p t n.entry && f.g.expires.all n.entry.time.earlier

theorem within_iff (f t) : withinTerm f t = true ↔
    ∃ n ∈ f.notices, Reply f t n ∧ InTerm f.g n.entry.time := by
  simp only [withinTerm,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,proof_iff,
    Reply,term_iff,and_assoc]

theorem Reply.seen {f t n} (r : Reply f t n) : n.entry.time.through t = true := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,seen⟩ := r
  exact seen

theorem inTerm_iff (f t) (live : InTerm f.g t) : withinTerm f t = true ↔ received f t = true := by
  rw [within_iff,reply_iff]
  constructor
  · rintro ⟨n,m,r,_⟩
    exact ⟨n,m,r⟩
  · rintro ⟨n,m,r⟩
    refine ⟨n,m,r,fun u h => ?_⟩
    have endAt := live u h
    have seen := r.seen
    simp only [Moment.through_iff,Moment.before_iff] at seen endAt ⊢
    omega

theorem visible_iff (f t) :
    received {f with notices := Hold.visible t f.notices} t = true ↔ received f t = true := by
  simp only [reply_iff,Hold.visible,List.mem_filter,Reply]
  constructor
  · rintro ⟨n,⟨m,_⟩,a⟩
    exact ⟨n,m,a⟩
  · rintro ⟨n,m,d,s,v⟩
    have r : Reply f t n := ⟨d,s,v⟩
    exact ⟨n,⟨m,r.seen⟩,r⟩

theorem within_visible (f t) :
    withinTerm {f with notices := Hold.visible t f.notices} t = true ↔ withinTerm f t = true := by
  rw [within_iff,within_iff]
  constructor
  · rintro ⟨n,m,r,i⟩
    exact ⟨n,(List.mem_filter.mp m).1,r,i⟩
  · rintro ⟨n,m,r,i⟩
    exact ⟨n,List.mem_filter.mpr ⟨m,r.seen⟩,r,i⟩

theorem keepReply (f : File) (t u : Moment) (xs : List Notice)
    (later : t.through u = true) (keep : ∀ n ∈ f.notices, n ∈ xs)
    (h : received f t = true) : received {f with notices := xs} u = true := by
  obtain ⟨n,m,d,s,i,p,a,b,c,w,k,v,now⟩ := (reply_iff ..).mp h
  apply (reply_iff ..).mpr
  refine ⟨n,keep n m,d,s,i,p,a,b,c,w,k,v,?_⟩
  simp only [Moment.through_iff] at now later ⊢
  omega


def Face (f : File) (t : Moment) :=
  Plain f ∧ (f.g.endVisible = true → InTerm f.g t) ∧ f.p.time.through t = true ∧
    f.p.identified = true ∧ f.p.person = f.p.named

def Right (f : File) (t : Moment) :=
  f.basis = .document ∧ Face f t ∧ f.p.lawException = false ∧
    f.p.handedByPrincipal = false ∧ f.p.named ∉ f.p.agreementNames ∧
    ¬ ∃ n ∈ f.notices, Reply f t n

def canDefer (f : File) (t : Moment) :=
  f.basis == .document && plain f && currentFace f.g t &&
    special f.p t (relevant f.g f.notices)

theorem canDefer_iff (f t) : canDefer f t = true ↔ Right f t := by
  simp only [canDefer,Bool.and_eq_true,beq_iff_eq,plain_iff,currentFace_iff,
    Verification.wait_iff,Waiting,Right,Face,InTerm,←reply_iff,received,List.any_eq_true,proof_iff]
  constructor
  · rintro ⟨⟨⟨b,l⟩,a⟩,i,p,h,_,_,_,e,d,k,v⟩
    exact ⟨b,⟨l,a,h,i,p⟩,e,d,k,v⟩
  · rintro ⟨b,⟨l,a,h,i,p⟩,e,d,k,v⟩
    have neq := l.1.2.1
    have simple : f.p.form = .simple := by
      obtain ⟨_,_,_,_,_,_,_,s,_⟩ := l
      exact s
    exact ⟨⟨⟨b,l⟩,a⟩,i,p,h,p.symm ▸ neq,neq,simple,e,d,k,v⟩

def menu (f : File) (t : Moment) : List Step :=
  if canDefer f t then [.defer,.ask .fromPrincipal,.ask .sealed] else []



theorem allowed (f t a) : a ∈ menu f t ↔
    Right f t ∧ (a = .defer ∨ a = .ask .fromPrincipal ∨ a = .ask .sealed) := by
  unfold menu
  rw [←canDefer_iff]
  cases canDefer f t <;> simp

theorem defer_iff (f t) : Step.defer ∈ menu f t ↔ Right f t := by
  simp [allowed]

theorem companyMenu (f : File) (org : f.g.firm = true) (doc : f.basis = .document) (t) :
    menu f t = Hold.menu f.g f.p t f.notices := by
  simp [menu,canDefer,doc,companyPlain f org,Hold.menu]

theorem oldCitizen (f : File) (citizen : f.g.firm = false) (t) (a : Step) :
    a ∉ Hold.menu f.g f.p t f.notices := by
  intro h
  have u := ((Hold.allowed ..).mp h).1.1
  simp [citizen] at u

theorem sufficient (f : File) (t) (n : Notice) (m : n ∈ f.notices)
    (r : Reply f t n) : menu f t = [] := by
  have no : ¬ Right f t := fun h => h.2.2.2.2.2 ⟨n,m,r⟩
  simp [menu,canDefer_iff,no]


theorem necessary (f : File) (t) (b : f.basis = .document) (a : Face f t)
    (l : f.p.lawException = false) (p : f.p.handedByPrincipal = false)
    (k : f.p.named ∉ f.p.agreementNames) :
    Step.defer ∉ menu f t ↔ ∃ n ∈ f.notices, Reply f t n := by
  rw [defer_iff,Right]
  simp [b,a,l,p,k]


theorem otherPerson (f : File) (t) (n : Notice) (wrong : n.entry.what.who ≠ f.p.named) :
    menu {f with notices := n :: f.notices} t = menu f t := by
  have same : canDefer {f with notices := n :: f.notices} t = canDefer f t := by
    apply Bool.eq_iff_iff.mpr
    simp [canDefer_iff,Right,Face,Plain,Signed,Reply,Proved,wrong]
  rw [menu,menu,same]



theorem optional (f : File) (t) (e : Item Delivery) (right : Step.defer ∈ menu f t)
    (who : e.what.recipient = f.p.person) (pay : Qualifies (proposed f.p) e) :
    Request.Choice.omit ∈ Request.choices f.p.bond e {} ∧
    Request.Choice.demand (Request.form f.p.bond f.p.person) ∈ Request.choices f.p.bond e {} ∧
    DutyToShow {} false = false ∧ DutyToShow {} true = true := by
  obtain ⟨_,⟨l,_,_,_,id⟩,_⟩ := (defer_iff ..).mp right
  have ne : e.what.recipient ≠ f.p.bond.debtor := by rw [who,id]; exact l.1.2.2
  have q : Qualifies {f.p.bond with creditor := e.what.recipient} e := by
    rw [who]; exact pay
  exact ⟨(Request.both ..).mpr ⟨l.1.1,ne,q,rfl,rfl,rfl,.inr rfl⟩,
    (Request.both ..).mpr ⟨l.1.1,ne,q,rfl,rfl,rfl,.inl (by rw [who])⟩,rfl,rfl⟩

end Dogma.Verification.CitizenWait
