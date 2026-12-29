import Dogma.HeirPortionBounds



set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion.Dates
open Promise
open History (Line Amounts)



def point (a : Input) (k : Key) :=
  match (locate a k).bind (fun b => b.source.defaultAt) with
  | none => a.h.start
  | some d => if d.through a.h.start then a.h.start else d

def dated (a : Input) (k : Key) : Input :=
  {a with h := {a.h with start := point a k}}

def post (a : Input) (u : Amounts) (doc : Key × Item Delivery) :=
  issue (dated a doc.1) u doc

theorem point_iff (a k b d) (l : locate a k = some b)
    (v : b.source.defaultAt = some d) (t : Moment) :
    (point a k).earlier t = true ↔ a.h.start.earlier t = true ∧ d.earlier t = true := by
  simp only [point,l,Option.bind,v]
  split <;> simp only [Moment.through_iff,Moment.before_iff] at * <;> omega

theorem window (a u doc j) (ok : post a u doc = some j) :
    ∃ b d w z, locate a doc.1 = some b ∧ b.source.defaultAt = some d ∧
      a.h.start.earlier doc.2.time = true ∧ d.earlier doc.2.time = true ∧
      doc.2.time.through a.h.cut = true ∧
      Single.process (applied a u b) (balanceAt a u b) b.terms (point a doc.1)
        doc.2.time doc.2 = some (w,z) ∧
      j = Single.record (balanceAt a u b) doc.2 z.successor.units := by
  obtain ⟨endAt,b,w,z,l,run,id⟩ := (issue_iff ..).mp ok
  change locate a doc.1 = some b at l
  obtain ⟨r,rec,_,_,_,_,valid⟩ := History.necessary _ _ _ _ _ _ _ _ run
  obtain ⟨⟨_,_,_,⟨d,src,_⟩,_⟩,_⟩ := (recover_iff ..).mp rec
  have file : (balanceAt (dated a doc.1) u b).file = b.source := by
    unfold balanceAt
    split <;> rfl
  rw [file] at src
  simp only [Routes.Tape.valid,Bool.and_eq_true] at valid
  obtain ⟨s,t⟩ := (point_iff _ _ _ _ l src _).mp valid.1.1.2
  exact ⟨b,d,w,z,l,src,s,t,endAt,run,id⟩



theorem oldStep (a u doc j) (ok : issue a u doc = some j) :
    post a u doc = some j := by
  obtain ⟨_,b,w,z,l,run,_⟩ := (issue_iff ..).mp ok
  obtain ⟨r,rec,_⟩ := History.necessary _ _ _ _ _ _ _ _ run
  obtain ⟨⟨_,_,_,⟨d,src,_,le⟩,_⟩,_⟩ := (recover_iff ..).mp rec
  have file : (balanceAt a u b).file = b.source := by
    unfold balanceAt
    split <;> rfl
  rw [file] at src
  have same : dated a doc.1 = a := by
    simp [dated,point,l,src,le]
  rw [post,same]
  exact ok

def replay (a : Input) (u : Amounts) :
    List (Key × Item Delivery) → Option (List Cession.Receipt)
  | [] => some []
  | d :: ds => do
    let j ← post a u d
    let rest ← replay a (u.add a.h.main.source.debt.key j) ds
    return j :: rest

def Steps (a : Input) (u : Amounts) (js : List Cession.Receipt) :=
  ∀ xs j ys, js = xs ++ j :: ys →
    post a (advance a u xs) (History.original j) = some j

theorem cons_iff (a u j js) :
    Steps a u (j :: js) ↔ post a u (History.original j) = some j ∧
    Steps a (u.add a.h.main.source.debt.key j) js := by
  constructor
  · intro s
    exact ⟨s [] j js rfl,fun xs r ys e => s (j :: xs) r ys (by rw [e]; rfl)⟩
  rintro ⟨p,q⟩ (_ | ⟨d,ds⟩) r ys e
  · cases e; exact p
  cases List.cons.inj e |>.1
  exact q ds r ys (List.cons.inj e).2

theorem replay_iff (a u ds js) : replay a u ds = some js ↔
    js.map History.original = ds ∧ Steps a u js := by
  have nil (v) : Steps a v [] := by intro xs j ys e; cases xs <;> cases e
  induction ds generalizing u js with
  | nil => cases js <;> simp [replay,nil]
  | cons d ds ih =>
    cases js with
    | nil => simp [replay,Option.bind_eq_some]
    | cons j js =>
      have pair : replay a u (d :: ds) = some (j :: js) ↔
          post a u d = some j ∧ replay a (u.add a.h.main.source.debt.key j) ds = some js := by
        simp [replay,Option.bind_eq_some]
      rw [pair]
      rw [cons_iff,List.map_cons,List.cons.injEq]
      constructor
      · rintro ⟨p,tail⟩
        obtain ⟨m,q⟩ := (ih _ _).mp tail
        have e := original _ _ _ _ p
        exact ⟨⟨e,m⟩,by rw [e]; exact p,q⟩
      rintro ⟨⟨rfl,m⟩,p,q⟩
      exact ⟨p,(ih _ _).mpr ⟨m,q⟩⟩

theorem independent (a : Input) (u ds) (js : List Cession.Receipt) (n m : Nat) :
    let changed : Input := {a with
      h := {a.h with entries := js, cover := {a.h.cover with spent := n}},
      separate := a.separate.map (fun c => {c with spent := m})}
    replay changed u ds = replay a u ds := by
  intro changed
  have same (v d) : post changed v d = post a v d := by
    dsimp only [changed]
    cases a with
    | mk h ys s => cases s <;> rfl
  induction ds generalizing u with
  | nil => rfl
  | cons d ds ih =>
    rw [replay,replay,same]
    simp only [ih]

def VerifiedAt (a : Input) :=
  ∀ xs j ys, a.h.entries = xs ++ j :: ys →
    Posting (dated a j.delivery.what.forKey) (History.tally a.h.main.source.debt.key xs) j

theorem book_iff (a) :
    replay a ⟨0,0⟩ a.h.book = some a.h.entries ↔
      a.h.entries.map History.original = a.h.book ∧ VerifiedAt a := by
  rw [replay_iff]
  simp only [Steps,post,posting_iff]
  rfl

end Dogma.Personal.Transfer.Heirs.HeirPortion.Dates
