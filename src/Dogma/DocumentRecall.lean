import Dogma.DocumentPortionBridge




set_option autoImplicit false
namespace Dogma.Personal.DocumentPortion.Recall
open Transfer Transfer.SuretyOutcome
open Papers.Listing (Sheet Viewpoint Status)
open OriginalReceipt (Duty Needed)
abbrev Slip := Cession.Receipt

def locate (k : Key) : Book → Option (Slip × Book)
  | [] => none
  | e::es => if e.delivery.uid = k then some (e,es) else locate k es

def Found (k : Key) (rs : Book) (e : Slip) (older : Book) :=
  e.delivery.uid = k ∧ ∃ later : Book, rs = later ++ (e :: older) ∧
    ∀ b ∈ later, b.delivery.uid ≠ k

theorem locate_iff (k rs e older) :
    locate k rs = some (e,older) ↔ Found k rs e older := by
  induction rs with
  | nil =>
    constructor
    · intro h; cases h
    · rintro ⟨_,l,h,_⟩; cases l <;> cases h
  | cons a rs ih =>
    rw [locate]
    split
    next eq =>
      constructor
      · intro h
        cases h
        exact ⟨eq,[],rfl,by simp⟩
      · rintro ⟨_,l,h,other⟩
        cases l with
        | nil => cases h; rfl
        | cons b l =>
          cases h
          exact False.elim (other _ (List.mem_cons_self ..) eq)
    next ne =>
      rw [ih]
      constructor
      · rintro ⟨eq,l,h,other⟩
        refine ⟨eq,a::l,by rw [h]; rfl,?_⟩
        intro b g
        rcases List.mem_cons.mp g with rfl|g
        · exact ne
        · exact other _ g
      · rintro ⟨eq,l,h,other⟩
        cases l with
        | nil =>
          cases h
          exact False.elim (ne eq)
        | cons b l =>
          cases h
          exact ⟨eq,l,rfl,fun z g => other z (List.mem_cons_of_mem _ g)⟩

def before (e : Slip) (ds : List MoneyEvent) :=
  ds.filter fun m => m.time.earlier e.delivery.time

def rewind (x : Input) (e : Slip) (rs : Book) : Option Input :=
  let a := {x.a with previous := before e x.a.previous, actual := e.delivery}
  let prior := (rs.map original).reverse
  if target e.delivery = address x.c.original then
    some {x with a := a, prior := prior, other := x.other.map fun b => {b with previous := before e b.previous}}
  else
    x.other.map fun b =>
      let side : Side := ⟨x.c.original,x.c.terms,x.a.birth,a.previous,b.own.map fun _ => x.c.i⟩
      ⟨sideCover x b,{a with previous := before e b.previous, birth := b.birth},
        some side,prior,x.complete⟩

theorem rewind_facts {x e rs y} (h : rewind x e rs = some y) :
    y.a.actual = e.delivery ∧ y.a.cut = x.a.cut ∧ y.prior = (rs.map original).reverse := by
  unfold rewind at h
  dsimp only at h
  split at h
  · cases h; exact ⟨rfl,rfl,rfl⟩
  · cases u : x.other with
    | none => rw [u] at h; cases h
    | some b => rw [u] at h; cases h; exact ⟨rfl,rfl,rfl⟩

def receipt (y : Input) (z : Result) : Slip := ⟨y.c.i.id,y.a.actual,z.successor.units⟩

def recover (x : Input) (k : Key) : Option Input := do
  let all ← book x
  let (e,rs) ← locate k all
  let y ← rewind x e rs
  let (ps,z) ← transfer y
  if ps = rs ∧ receipt y z = e then some y else none

def Recovered (x : Input) (k : Key) (y : Input) :=
  ∃ all, History x all ∧ ∃ e rs, Found k all e rs ∧ rewind x e rs = some y ∧
    ∃ z, Established y rs z ∧ receipt y z = e

theorem recover_iff (x k y) : recover x k = some y ↔ Recovered x k y := by
  simp only [recover,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨all,b,⟨e,rs⟩,l,v,r,⟨ps,z⟩,t,h⟩
    change (if ps = rs ∧ receipt v z = e then some v else none) = some y at h
    split at h
    next ok =>
      cases h
      obtain ⟨rfl,g⟩ := ok
      exact ⟨all,(history_iff ..).mp b,e,ps,(locate_iff ..).mp l,r,
        z,(transfer_iff ..).mp t,g⟩
    next => cases h
  · rintro ⟨all,b,e,rs,l,r,z,t,g⟩
    refine ⟨all,(history_iff ..).mpr b,(e,rs),(locate_iff ..).mpr l,y,r,
      (rs,z),(transfer_iff ..).mpr t,?_⟩
    simp [g]

theorem identity {x k y} (h : Recovered x k y) :
    y.a.actual.uid = k ∧ y.a.cut = x.a.cut ∧ y.a.actual.time.through x.a.cut = true ∧
    ∃ all rs z, History x all ∧ Established y rs z ∧ Found k all (receipt y z) rs ∧
      y.prior = (rs.map original).reverse := by
  obtain ⟨all,b,e,rs,l,r,z,t,g⟩ := h
  obtain ⟨m,n,p⟩ := rewind_facts r
  exact ⟨by rw [m]; exact l.1,n,by rw [← n]; exact (parties t.2).2.2.2.2.2,
    all,rs,z,b,t,by rw [g]; exact l,p⟩

end Dogma.Personal.DocumentPortion.Recall
