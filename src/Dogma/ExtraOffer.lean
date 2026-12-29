import Dogma.OfferEntireDecision




set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.ExtraOffer
open Actor PersonalOffer

abbrev Reply := Item Response


def select : List Reply → Option (Option Reply)
  | [] => some none
  | [x] => if x.what.act == .decline then some (some x) else none
  | _ => none

def Seen (f : File) (r : Option Reply) : Prop :=
  given f.t f.cut f.answers = r.toList ∧ ∀ x, r = some x → x.what.act = .decline

theorem select_iff (f r) : select (given f.t f.cut f.answers) = some r ↔ Seen f r := by
  cases e : given f.t f.cut f.answers with
  | nil => cases r <;> simp [Seen,e,select,Option.toList]
  | cons x xs =>
    cases xs with
    | nil =>
      cases h : x.what.act <;> cases r <;>
        simp [Seen,select,e,h,Option.toList] <;> rintro rfl <;> simp [h]
    | cons => cases r <;> simp [Seen,e,select,Option.toList]

def gate (a : Ledger) (f : File) : Bool :=
  let t := f.t
  let b := t.frame.principal
  admissible a && aligned a f && t.frame.assigned && t.frame.remote &&
    b.direct t.frame.asDebtor && decide (b.units ≤ t.frame.proposal.what.units) &&
    available t f.cut f.answers

structure Ready (a : Ledger) (f : File) : Prop where
  valid : Valid a
  link : Coherent a f
  order : Commissioned f.t.frame
  outsider : Outsider f.t.frame
  subject : Qualifies f.t.frame.principal f.t.frame.asDebtor
  size : f.t.frame.principal.units ≤ f.t.frame.proposal.what.units
  log : available f.t f.cut f.answers = true

theorem gate_iff (a f) : gate a f = true ↔ Ready a f := by
  simp only [gate,Bool.and_eq_true,admissible_iff,aligned_iff,assigned_iff,remote_iff,
    Dogma.direct_iff,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨u,w,i,j,k,n,g⟩ => ⟨u,w,i,j,k,n,g⟩,
    fun ⟨u,w,i,j,k,n,g⟩ => ⟨u,w,i,j,k,n,g⟩⟩

def scan (a : Ledger) (o : Option File) := do
  let f ← active a o
  if gate a f then (select (given f.t f.cut f.answers)).map (fun r => (f,r))
  else none

def History (a : Ledger) (o : Option File) (f : File) (r : Option Reply) :=
  active a o = some f ∧ Ready a f ∧ Seen f r

theorem scan_iff (a o f r) : scan a o = some (f,r) ↔ History a o f r := by
  cases e : active a o with
  | none => simp [scan,History,e]
  | some g =>
    by_cases w : g = f
    · subst g
      cases k : gate a f <;> simp [scan,History,e,←gate_iff,k,Option.map_eq_some',select_iff]
    · cases k : gate a g <;> simp [scan,History,e,k,w,Option.map_eq_some']

variable {a : Ledger} {o : Option File} {f : File} {r : Option Reply}

theorem seen_iff_old (f : File) (c : Option Choice) :
    (∃ r, Seen f r ∧ r.map (·.what.act) = c) ↔ Observed f c ∧ c ≠ some .accept := by
  constructor
  · rintro ⟨_|x,⟨h,d⟩,rfl⟩
    · exact ⟨h,by decide⟩
    · exact ⟨⟨x,h,rfl⟩,by simp [d x rfl]⟩
  cases c with
  | none => exact fun h => ⟨none,⟨h.1,by simp⟩,rfl⟩
  | some c =>
    rintro ⟨⟨x,h,d⟩,n⟩
    cases c with
    | accept => exact (n rfl).elim
    | decline => exact ⟨some x,⟨h,by simpa using d⟩,by simp [d]⟩

theorem directed_reply {x} (h : History a o f (some x)) :
    x ∈ f.answers ∧ x.time.through f.cut = true ∧ x.uid ≠ f.t.frame.proposal.uid ∧
    x.deal = a.principal.deal ∧ x.what.byWhom = a.principal.creditor ∧
    x.what.toWhom = a.third ∧ x.what.debt = a.principal ∧
    x.what.offer = f.t.frame.proposal.uid ∧ f.t.frame.proposal.time.earlier x.time = true ∧
    x.what.act = .decline := by
  have mem : x ∈ given f.t f.cut f.answers := by rw [h.2.2.1]; exact List.mem_cons_self _ _
  have d := (directed ..).mp mem
  rw [h.2.1.link.1,h.2.1.link.2.1] at d
  obtain ⟨m,t,i,g,b,u,k,v,y,_⟩ := d
  exact ⟨m,t,i,g,b,u,k,v,y,h.2.2.2 x rfl⟩

def entry (z : Item Order) : Entry := ⟨z.uid,z.deal,z.time,.assignment z.what⟩



theorem mandate (h : Ready a f) (v : Reading) :
    grounds v f.t = [.order] ∧ ∃ z ∈ f.t.frame.directions,
      Instruction a.principal f.t.frame.proposal z ∧ z.uid ≠ f.t.frame.proposal.uid ∧
      z.time.earlier f.t.frame.proposal.time = true ∧ entry z ∈ current a := by
  refine ⟨by simp [grounds,(assigned_iff ..).mpr h.order],?_⟩
  obtain ⟨z,m,i,n,t⟩ := (visibleOrder _ h.order).2
  rw [h.link.1] at i
  refine ⟨z,m,i,n,t,?_⟩
  have time : f.t.frame.proposal.time.through f.cut = true := by
    have u := h.log
    simp only [available,Bool.and_eq_true,and_assoc] at u
    exact u.1
  have zt : z.time.through f.cut = true := by
    rw [Moment.through_iff] at time ⊢
    rw [Moment.before_iff] at t
    omega
  have mem : entry z ∈ issued f :=
    List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨m,zt⟩,rfl⟩
  rw [h.link.2.2.1] at mem
  refine List.mem_filter.mpr ⟨(List.mem_filter.mp mem).1,(fits_iff ..).mpr ?_⟩
  obtain ⟨g,b,u,c,k,_,w⟩ := i
  exact ⟨g,b,u.trans h.link.2.1,c,k,w⟩



inductive Measure where
  | reserve
  | exactOnly
  deriving Repr, DecidableEq

def Clear (t : Tender) := t.selectPerson = [] ∧ t.elsewhereDefective = false

def clear (t : Tender) := t.selectPerson.isEmpty && !t.elsewhereDefective

theorem clear_iff (t) : clear t = true ↔ Clear t := by
  cases e : t.selectPerson <;> simp [e,clear,Clear,List.isEmpty]

def whole (m : Measure) (t : Tender) : Verdict :=
  if !clear t then .mayRefuse
  else if inFull t then .required
  else if m == .exactOnly then .mayRefuse else .unresolved

def Over (t : Tender) := t.frame.principal.units < t.frame.proposal.what.units

theorem bounds (h : Ready a f) (m : Measure) :
    (whole m f.t = .required ↔ Clear f.t ∧ f.t.frame.proposal.what.units = a.principal.units) ∧
    (whole m f.t = .mayRefuse ↔ ¬ Clear f.t ∨ Over f.t ∧ m = .exactOnly) ∧
    (whole m f.t = .unresolved ↔ Clear f.t ∧ Over f.t ∧ m = .reserve) := by
  rw [← h.link.1]
  have n := h.size
  have s : Over f.t ↔ f.t.frame.proposal.what.units ≠ f.t.frame.principal.units := by
    unfold Over; omega
  by_cases k : f.t.frame.proposal.what.units = f.t.frame.principal.units <;>
    cases b : clear f.t <;> cases m <;> simp [whole,inFull,s,k,←clear_iff,b]


def record (a : Ledger) (r : Option Reply) (w : Verdict) : Outcome :=
  let b := settle a.principal.units 0
  let c := r.map (·.what.act)
  {before a with receipt := some (⟨c,c.bind (permission w false),
    Verification.stillOwed a.principal b⟩,b)}

def supplement (m : Measure) (a : Ledger) (o : Option File) :=
  (scan a o).map fun (f,r) => record a r (whole m f.t)

theorem supplement_iff (m a o z) : supplement m a o = some z ↔
    ∃ f r, History a o f r ∧ record a r (whole m f.t) = z := by
  rw [supplement,Option.map_eq_some']
  constructor
  · rintro ⟨⟨f,r⟩,h,e⟩
    exact ⟨f,r,(scan_iff ..).mp h,e⟩
  rintro ⟨f,r,h,e⟩
  exact ⟨(f,r),(scan_iff ..).mpr h,e⟩

theorem same_limit (h : Ready a f) :
    (Same f.t.frame ↔ f.t.frame.proposal.what.units = a.principal.units) ∧
    (Over f.t → ¬ Proper f.t ∧ ∀ v, must v f.t = false) := by
  have le := h.size
  constructor
  · rw [Same,←h.link.1]
    exact ⟨fun y => Nat.le_antisymm y.2 le,fun e => ⟨h.subject,Nat.le_of_eq e⟩⟩
  intro n
  have u : ¬ Proper f.t := fun p => (Nat.not_le_of_gt n) p.2.1.2
  exact ⟨u,fun v => Bool.eq_false_iff.mpr fun p => u ((required_iff ..).mp p).1⟩

theorem missed (act : active a o = some f) (over : Over f.t) (v : Reading) :
    Entire.read v a o = none := by
  have no (g : File) (e : active a o = some g) (s : Same g.t.frame) : False := by
    cases Option.some.inj (e.symm.trans act)
    exact Nat.not_le_of_gt over s.2
  cases y : Entire.read v a o with
  | none => rfl
  | some z =>
    rcases (Entire.read_iff ..).mp y with ⟨_,⟨b,_⟩|⟨g,w,e,_,j,_⟩⟩|⟨_,g,e,_,k,_⟩
    · rw [b] at act; contradiction
    · exact (no g e (details j).1.2.2.2.1).elim
    · exact (no g e k.2.2.2.1).elim

theorem proper_exact (h : Ready a f)
    (e : f.t.frame.proposal.what.units = f.t.frame.principal.units) (v : Reading) :
    Within f.t ∧ (Proper f.t ↔ Clear f.t) ∧ (must v f.t = true ↔ Clear f.t) := by
  have s : Same f.t.frame := ⟨h.subject,Nat.le_of_eq e⟩
  have p : Proper f.t ↔ Clear f.t :=
    ⟨fun u => ⟨u.2.2.2.1,u.2.2.1⟩,fun u => ⟨h.outsider,s,u.2,u.1,.inl e⟩⟩
  exact ⟨⟨by rw [h.link.1]; exact h.valid.1,h.order.1,h.outsider,s,.inl e⟩,p,
    (required_iff ..).trans ⟨fun u => p.mp u.1,fun u => ⟨p.mpr u,.order,h.order⟩⟩⟩

theorem old_exact (h : History a o f r)
    (e : f.t.frame.proposal.what.units = f.t.frame.principal.units) (v m) :
    Entire.read v a o = some (record a r (whole m f.t)) := by
  obtain ⟨act,k,s⟩ := h
  obtain ⟨w,p,_⟩ := proper_exact k e v
  have grade : assess v f.t = whole m f.t := by
    have j := assess_iff v f.t w
    have exc := proper_iff f.t w
    cases b : clear f.t with
    | true =>
      simp only [whole,b,inFull,e,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,
        if_false,if_true]
      exact (j _).mpr ⟨p.mpr ((clear_iff ..).mp b),.order,k.order⟩
    | false =>
      have ex : Excuse f.t := by
        apply Classical.byContradiction
        intro bad
        have u := (clear_iff ..).mpr (p.mp (exc.mpr bad))
        rw [b] at u; contradiction
      simpa [whole,b] using (j .mayRefuse).mpr ex
  let c := r.map (·.what.act)
  have obs : Observed f c ∧ c ≠ some .accept :=
    (seen_iff_old ..).mp ⟨r,s,rfl⟩
  have j : review v f = some (build v f c) := (review_iff ..).mpr
    ⟨w,k.log,c,obs.1,(build_iff v f c _ w).mp rfl⟩
  refine Entire.former ((Before.read_iff ..).mpr
    ⟨k.valid,.inr ⟨f,_,act,k.link,j,?_⟩⟩)
  have u := counted f.t c w
  rw [paid,if_neg obs.2,k.link.1] at u
  have pos := Nat.ne_of_gt k.valid.2.2.2.1
  have due : Verification.stillOwed a.principal (settle a.principal.units 0) =
      some a.principal.answer := by simp [Verification.stillOwed,settle,pos]
  have g : c.bind (permission (whole m f.t) (mayTake v f.t)) =
      c.bind (permission (whole m f.t) false) := by
    cases cc : c with
    | none => rfl
    | some x =>
      cases x with
      | decline => rfl
      | accept => exact (obs.2 cc).elim
  simp only [record,before,Report.demands,build,reply,result,grade,u,k.link.1,
    k.link.2.2.2.2,due,Option.toList,List.cons_append,List.nil_append,g,c]

def read (v : Reading) (m : Measure) (a : Ledger) (o : Option File) :=
  match Entire.read v a o with
  | some z => some z
  | none => supplement m a o

theorem former {v z} (ok : Entire.read v a o = some z) (m) :
    read v m a o = some z := by rw [read,ok]

theorem fromHistory (h : History a o f r) (v m) :
    read v m a o = some (record a r (whole m f.t)) := by
  rcases Nat.eq_or_lt_of_le h.2.1.size with e|n
  · exact former (old_exact h e.symm v m) m
  rw [read,missed h.1 n v]
  exact (supplement_iff ..).mpr ⟨f,r,h,rfl⟩

theorem read_iff (v m a o z) :
    read v m a o = some z ↔ Entire.read v a o = some z ∨
      ∃ f r, History a o f r ∧ Over f.t ∧ record a r (whole m f.t) = z := by
  constructor
  · unfold read
    cases x : Entire.read v a o with
    | some w => exact Or.inl
    | none =>
      intro y
      obtain ⟨f,r,h,rfl⟩ := (supplement_iff ..).mp y
      rcases Nat.eq_or_lt_of_le h.2.1.size with e|n
      · rw [old_exact h e.symm v m] at x; contradiction
      exact .inr ⟨f,r,h,n,rfl⟩
  rintro (g|⟨f,r,h,_,rfl⟩)
  · exact former g m
  exact fromHistory h v m

theorem third {v m z} (ok : read v m a o = some z) (d : Demand) :
    (d ∈ z.demands ∧ d.against = a.third) ↔
    ∃ p, a.contract = some p ∧ Independent a p ∧
      Origin.applyAction (action p) none (.create (promise p)) =
        some (.established (promise p)) ∧ (promise p).answer = d := by
  have law : (d ∈ z.demands ∧ d.against = a.third) ↔
      ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
    rcases (read_iff ..).mp ok with l|⟨_,_,h,_,rfl⟩
    · exact Entire.third l d
    exact third_iff h.2.1.valid d
  rw [law]
  exact ⟨fun ⟨p,q,b,k⟩ => ⟨p,q,b,created a p b,k⟩,fun ⟨p,q,b,_,k⟩ => ⟨p,q,b,k⟩⟩

theorem informed {v m z} (ok : read v m a o = some z) (e) :
    e ∈ z.learned ↔ Informed a e := by
  rcases (read_iff ..).mp ok with l|⟨_,_,_,_,rfl⟩
  · exact Entire.informed l e
  exact knowledge ..



theorem refused (v m) (act : active a o = some f) (va : Valid a) (co : Coherent a f)
    (i : Commissioned f.t.frame) (u : Outsider f.t.frame)
    (q : Qualifies a.principal f.t.frame.asDebtor)
    (n : a.principal.units ≤ f.t.frame.proposal.what.units)
    (av : available f.t f.cut f.answers = true) (ob : Observed f (some .decline)) :
    ∃ z, read v m a o = some z ∧
      (∀ e, e ∈ z.learned ↔ Informed a e) ∧
      z.receipt = some (⟨some .decline,permission (whole m f.t) false .decline,
        some a.principal.answer⟩,⟨0,a.principal.units,0⟩) ∧
      ∀ d, d ∈ z.demands ↔ d = a.principal.answer ∨
        ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d := by
  obtain ⟨x,seen,b⟩ := ob
  have h : History a o f (some x) :=
    ⟨act,⟨va,co,i,u,co.1.symm ▸ q,by rw [co.1]; exact n,av⟩,seen,by simpa using b⟩
  have k := fromHistory h v m
  refine ⟨_,k,informed k,?_,claims a⟩
  simp [record,b,Verification.stillOwed,settle,Nat.ne_of_gt va.2.2.2.1]



theorem alone (h : History a o f r) (v m)
    (absent : ¬ ∃ p, a.contract = some p ∧ Independent a p) :
    ∃ z, read v m a o = some z ∧
      (∀ e, e ∈ z.learned ↔ Informed a e) ∧ z.demands = [a.principal.answer] ∧
      ∀ d ∈ z.demands, d.against ≠ a.third := by
  have k := fromHistory h v m
  have empty : direct a = none := by
    cases e : direct a with
    | none => rfl
    | some b =>
      obtain ⟨p,hp,i,_⟩ := (Before.direct_iff ..).mp e
      exact (absent ⟨p,hp,i⟩).elim
  refine ⟨_,k,informed k,by simp [record,before,empty,Option.toList],?_⟩
  intro d u eq
  obtain ⟨p,hp,i,_⟩ := (third k d).mp ⟨u,eq⟩
  exact absent ⟨p,hp,i⟩

theorem borrowed_deal {p : Item Pact} (c : a.contract = some p)
    (same : p.deal = a.principal.deal ∨
      ∃ i, entry i ∈ current a ∧ p.deal = i.what.internalDeal) :
    ¬ ∃ q, a.contract = some q ∧ Independent a q := by
  rintro ⟨q,d,b⟩
  cases Option.some.inj (c.symm.trans d)
  rcases same with e|⟨i,y,e⟩
  · exact b.1 e
  obtain ⟨mem,ok⟩ := List.mem_filter.mp y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,sep⟩ := b
  exact (sep (entry i) mem).2 i.what rfl ((fits_iff ..).mp ok) e

end Dogma.Foreign.PartialDefence.Before.ExtraOffer
