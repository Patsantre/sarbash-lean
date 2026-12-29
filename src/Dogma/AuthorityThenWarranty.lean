import Dogma.AuthorityThenPrior

set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen
open Holder.Document Warranty Warranty.Classification





structure Inquiry where
  initial : Book
  target : Sale
  previous : Option Sale := none




def basis (q : Inquiry) (k : Moment) :=
  match q.previous with
  | none => current q.initial q.target.doc k
  | some a => prior q.initial a q.target q.target.doc.m.date k &&
      power a.doc q.target.roll k != some false

def BasisAt (q : Inquiry) (k : Moment) : Prop :=
  match q.previous with
  | none => Current q.initial q.target.doc k
  | some a => Prior q.initial a q.target q.target.doc.m.date k ∧
      power a.doc q.target.roll k ≠ some false

theorem basis_iff (q k) : basis q k = true ↔ BasisAt q k := by
  cases g : q.previous <;> simp [basis, BasisAt, g, current_iff, prior_iff]




def supports (q : Inquiry) (k : Moment) (why : Concern) :=
  (original q.initial q.target k).isSome && basis q k &&
  match why with
  | .authority => q.previous.all (fun a => a.roll == q.target.roll) &&
      power q.target.doc q.target.roll k == some false
  | .prior m => q.previous.any (fun a => a.doc.m == m)
  | _ => false

def Supported (q : Inquiry) (k : Moment) (why : Concern) : Prop :=
  (∃ z ys, transfer q.initial.bonds q.target.doc k q.target.proofs q.target.votes = some (z,ys)) ∧
  BasisAt q k ∧
  match why with
  | .authority => (∀ a, q.previous = some a → a.roll = q.target.roll) ∧
      Covers q.target.doc q.target.roll k ∧ ¬ Active q.target.doc q.target.roll
  | .prior m => ∃ a, q.previous = some a ∧ a.doc.m = m
  | _ => False

theorem supports_iff (q k why) : supports q k why = true ↔ Supported q k why := by
  have old : (original q.initial q.target k).isSome = true ↔
      ∃ z ys, transfer q.initial.bonds q.target.doc k q.target.proofs q.target.votes = some (z,ys) := by
    unfold original
    cases transfer q.initial.bonds q.target.doc k q.target.proofs q.target.votes with
    | none => simp
    | some p => cases p; simp
  cases why <;> simp [supports, Supported, old, basis_iff, lack_iff, and_assoc]
  all_goals cases g : q.previous <;> simp [g, Option.any, Option.all]




structure Stamp where
  row : Finding
  about : Draft
  pos : Nat
  learned : Nat

def Stamp.whenAt (e : Stamp) : Moment := ⟨e.row.time,e.pos⟩
def Stamp.report (e : Stamp) : Moment := ⟨e.row.known,e.learned⟩

def verifies (q : Inquiry) (cut seen : Moment) (e : Stamp) :=
  e.about == q.target.doc && e.whenAt == q.target.doc.m.date &&
  q.target.doc.m.date.through cut && cut.through seen &&
  e.whenAt.through e.report && e.report.through seen && supports q e.report e.row.why

def Verified (q : Inquiry) (cut seen : Moment) (e : Stamp) :=
  e.about = q.target.doc ∧ e.whenAt = q.target.doc.m.date ∧
  q.target.doc.m.date.through cut = true ∧ cut.through seen = true ∧
  e.whenAt.through e.report = true ∧ e.report.through seen = true ∧ Supported q e.report e.row.why

theorem verifies_iff (q cut seen e) :
    verifies q cut seen e = true ↔ Verified q cut seen e := by
  simp [verifies, Verified, supports_iff, and_assoc]

structure Policy where
  agreed : List Key := []
  allowed : Bool := true
  scope : Scope := .narrow
  voice : Voice := .context

def legacy (q : Inquiry) (cut seen : Moment) (p : Policy) (es : List Stamp) :=
  notes q.target.doc.m (es.map Stamp.row) cut.day seen.day p.agreed p.allowed p.scope p.voice


def checked (q : Inquiry) (cut seen : Moment) (p : Policy) (es : List Stamp) :=
  legacy q cut seen p (es.filter (verifies q cut seen))

theorem checked_iff (q cut seen p es r) :
    r ∈ checked q cut seen p es ↔
      ∃ e ∈ es, Verified q cut seen e ∧
        reaches q.target.doc.m cut.day seen.day e.row = true ∧
        shift p.agreed p.allowed e.row.why = false ∧
        r = route q.target.doc.m p.scope p.voice e.row.why := by
  simp only [checked, legacy, entry, List.mem_map, List.mem_filter, verifies_iff]
  constructor
  · rintro ⟨_,_,_,⟨e,⟨i,v⟩,rfl⟩,h,w,j⟩
    exact ⟨e,i,v,h,w,j⟩
  · rintro ⟨e,i,v,h,w,j⟩
    have d := (Moment.through_iff ..).mp v.2.2.1
    have s := (Moment.through_iff ..).mp v.2.2.2.1
    exact ⟨by omega,by omega,_,⟨e,⟨i,v⟩,rfl⟩,h,w,j⟩

theorem singleton_iff (q cut seen p e) :
    checked q cut seen p [e] = legacy q cut seen p [e] ↔
      legacy q cut seen p [e] = [] ∨ Verified q cut seen e := by
  rw [← verifies_iff]
  cases h : verifies q cut seen e
  · have empty : legacy q cut seen p [] = [] := by simp [legacy,notes,defects]
    simp only [checked, List.filter, h, Bool.false_eq_true, if_false, empty, or_false]
    exact eq_comm
  · simp [checked, h]



def retain (q : Inquiry) (cut seen : Moment) (e : Stamp) :=
  match e.row.why with
  | .authority | .prior _ => verifies q cut seen e
  | _ => true

def overlay (q : Inquiry) (cut seen : Moment) (p : Policy) (es : List Stamp) :=
  legacy q cut seen p (es.filter (retain q cut seen))

theorem overlay_entry (q cut seen p es r) :
    r ∈ overlay q cut seen p es ↔
      ∃ e ∈ es, retain q cut seen e = true ∧ r ∈ legacy q cut seen p [e] := by
  simp only [overlay, legacy, entry, List.mem_map, List.mem_filter,
    List.mem_cons, List.not_mem_nil, or_false, exists_eq_left]
  constructor
  · rintro ⟨u,v,_,⟨e,⟨i,w⟩,rfl⟩,a,t,g⟩
    exact ⟨e,i,w,u,v,_,rfl,a,t,g⟩
  · rintro ⟨e,i,w,u,v,_,rfl,a,t,g⟩
    exact ⟨u,v,_,⟨e,⟨i,w⟩,rfl⟩,a,t,g⟩

theorem legacy_cons (q cut seen p e es) :
    legacy q cut seen p (e::es) = legacy q cut seen p [e] ++ legacy q cut seen p es := by
  unfold legacy notes
  split
  · simp only [defects, List.map, List.filter]
    split <;> simp
  · rfl

theorem filter_iff (q cut seen p es) (keep : Stamp → Bool) :
    (legacy q cut seen p (es.filter keep)).length ≤ (legacy q cut seen p es).length ∧
    (legacy q cut seen p (es.filter keep) = legacy q cut seen p es ↔
      ∀ e ∈ es, legacy q cut seen p [e] ≠ [] → keep e = true) := by
  induction es with
  | nil => simp
  | cons a es ih =>
    obtain ⟨le,ih⟩ := ih
    rw [legacy_cons, List.filter]
    cases h : keep a
    · have eq : legacy q cut seen p (es.filter keep) =
          legacy q cut seen p [a] ++ legacy q cut seen p es ↔
          legacy q cut seen p [a] = [] ∧ legacy q cut seen p (es.filter keep) = legacy q cut seen p es := by
        constructor
        · intro same
          have len := congrArg List.length same
          rw [List.length_append] at len
          have empty : legacy q cut seen p [a] = [] := by
            cases g : legacy q cut seen p [a] with
            | nil => rfl
            | cons b bs => rw [g,List.length_cons] at len; omega
          exact ⟨empty,by simpa [empty] using same⟩
        · rintro ⟨e,k⟩
          rw [e,k]; rfl
      simp [eq, ih, h, List.length_append]
      all_goals omega
    · simp only [if_true]
      rw [legacy_cons q cut seen p a (es.filter keep)]
      simp only [List.length_append]
      constructor
      · omega
      · have cancel (xs ys zs : List Request) : xs ++ ys = xs ++ zs ↔ ys = zs := by
          induction xs with
          | nil => rfl
          | cons x xs ih => simp [ih]
        rw [cancel,ih]
        simp [h]



theorem overlay_iff (q cut seen p es) :
    overlay q cut seen p es = legacy q cut seen p es ↔
      ∀ e ∈ es, legacy q cut seen p [e] ≠ [] → retain q cut seen e = true :=
  (filter_iff _ _ _ _ _ _).2

theorem unchanged_iff (q cut seen p es) :
    checked q cut seen p es = legacy q cut seen p es ↔
      ∀ e ∈ es, legacy q cut seen p [e] ≠ [] → Verified q cut seen e := by
  simp only [checked, (filter_iff q cut seen p es (verifies q cut seen)).2, verifies_iff]



def candidate (q : Inquiry) (k : Moment) (why : Concern) : Stamp :=
  let m := q.target.doc.m
  ⟨⟨m.deal,m.key,m.old,m.date.day,k.day,why,true,true,m⟩,q.target.doc,m.date.pos,k.pos⟩

def ask (q : Inquiry) (k cut seen : Moment) (p : Policy) (why : Concern) :=
  checked q cut seen p [candidate q k why]

theorem ask_iff (q k cut seen p why r) :
    r ∈ ask q k cut seen p why ↔
      q.target.doc.m.date.through cut = true ∧ cut.through seen = true ∧
      q.target.doc.m.date.through k = true ∧ k.through seen = true ∧
      Supported q k why ∧ r = route q.target.doc.m p.scope p.voice why := by
  rw [ask, checked_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_left, Verified, candidate, Stamp.whenAt,
    Stamp.report, true_and]
  constructor
  · rintro ⟨⟨d,s,t,o,ok⟩,_,_,j⟩
    exact ⟨d,s,t,o,ok,j⟩
  · rintro ⟨d,s,t,o,ok,j⟩
    refine ⟨⟨d,s,t,o,ok⟩,?_,?_,j⟩
    · have l := (Moment.through_iff ..).mp d
      have u := (Moment.through_iff ..).mp t
      have y := (Moment.through_iff ..).mp o
      rw [scope]
      dsimp only
      refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,by omega,by omega,by omega,?_⟩
      have h := ok.2.2
      cases why <;> simp [inTime, matched] at h ⊢
      obtain ⟨a,g,rfl⟩ := h
      have v := ok.2.1
      rw [BasisAt,g] at v
      obtain ⟨⟨_,_,_,_,same,early⟩,_⟩ := v
      have le := (Moment.before_iff ..).mp early
      exact ⟨by omega,same,early⟩
    · have h := ok.2.2
      cases why <;> simp [shift] at h ⊢



theorem single_failure (b c k cut seen p z ys)
    (ok : original b c k = some (z,ys)) (time : Current b c.doc k)
    (roll : Covers c.doc c.roll k)
    (d : c.doc.m.date.through cut = true) (s : cut.through seen = true)
    (u : c.doc.m.date.through k = true) (v : k.through seen = true) :
    route c.doc.m p.scope p.voice .authority ∈ ask ⟨b,c,none⟩ k cut seen p .authority ↔
      post b c k = none := by
  have old : ∃ z ys, transfer b.bonds c.doc k c.proofs c.votes = some (z,ys) := ⟨z,ys,ok⟩
  have dated := (current_iff ..).mpr time
  rw [ask_iff]
  simp [Supported, BasisAt, old, d, s, u, v, time, roll, post, dated, ok, power_iff]

theorem ended (w u v) (active : Live w u) (earlier : u.earlier v = true)
    (off : ¬ Live w v) :
    (∃ d, w.last = some d ∧ u.through d = true ∧ d.earlier v = true) ∨
    (∃ d, w.withdrawn = some d ∧ u.earlier d = true ∧ d.through v = true) := by
  cases l : w.last <;> cases r : w.withdrawn <;>
    simp [Live, l, r, Moment.through_iff, Moment.before_iff] at active earlier off ⊢ <;> omega



theorem paired_loss (b c a k) (h : Supported ⟨b,c,some a⟩ k .authority) :
    a.roll = c.roll ∧
    ∃ w ∈ c.roll.windows, Live w a.doc.m.date ∧
       ((∃ d, w.last = some d ∧ a.doc.m.date.through d = true ∧ d.earlier c.doc.m.date = true) ∨
        (∃ d, w.withdrawn = some d ∧ a.doc.m.date.earlier d = true ∧ d.through c.doc.m.date = true)) := by
  obtain ⟨_,ctx,same,_,off⟩ := h
  have eq : a.roll = c.roll := same a rfl
  change Prior b a c c.doc.m.date k ∧ _ at ctx
  obtain ⟨_,_,_,⟨_,_,_,_,⟨w,i,onW⟩,_⟩,_,early⟩ := ctx.1
  rw [eq] at i
  exact ⟨eq,w,i,onW,ended w _ _ onW early (fun live => off ⟨w,i,live⟩)⟩



def assess (q : Inquiry) (k cut seen : Moment) (p : Policy) :=
  (match q.previous with
   | none => []
   | some a => ask q k cut seen p (.prior a.doc.m)) ++ ask q k cut seen p .authority

theorem assess_iff (q k cut seen p r) :
    r ∈ assess q k cut seen p ↔
      q.target.doc.m.date.through cut = true ∧ cut.through seen = true ∧
      q.target.doc.m.date.through k = true ∧ k.through seen = true ∧
      ∃ why, Supported q k why ∧ r = route q.target.doc.m p.scope p.voice why := by
  rw [assess, Joint.append]
  constructor
  · rintro (earlier | auth)
    · cases eq : q.previous with
      | none => simp [eq] at earlier
      | some a =>
        rw [eq] at earlier
        obtain ⟨d,s,u,v,h,j⟩ := (ask_iff ..).mp earlier
        exact ⟨d,s,u,v,_,h,j⟩
    · obtain ⟨d,s,u,v,h,j⟩ := (ask_iff ..).mp auth
      exact ⟨d,s,u,v,_,h,j⟩
  · rintro ⟨d,s,u,v,why,h,j⟩
    have live := h.2.2
    cases why <;> simp only at live
    case authority => exact .inr ((ask_iff ..).mpr ⟨d,s,u,v,h,j⟩)
    case prior =>
      obtain ⟨a,eq,rfl⟩ := live
      rw [eq]
      exact .inl ((ask_iff ..).mpr ⟨d,s,u,v,h,j⟩)
    all_goals contradiction

end Dogma.Cession.AuthorityThen
