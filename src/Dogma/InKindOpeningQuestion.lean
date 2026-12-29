import Dogma.InKindOpeningLaw
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 16000
namespace Dogma.Assumption.Takeover.InKindNext.Opening
open Secondary Secondary.Means.Instant Offset


def Entitled (f : File) (w : World) (z : Nat) :=
  ∃ n a b x, Slice f w n a b ∧
    Means.Course (stock f a) n (reduction f a b) 0 x x ∧
    min f.book.relation.bound (Means.access f.view.treatment x (free f w b)) = z

theorem reachable_iff (f w z) :
    (∃ r, assess f w = some (.amount r) ∧ r.eligible.allows z = true) ↔
      Entitled f w z := by
  have law (n a b) (h : Slice f w n a b) :
      (describe f w n a b).eligible.allows z = true ↔
      ∃ x, Means.Course (stock f a) n (reduction f a b) 0 x x ∧
        min f.book.relation.bound (Means.access f.view.treatment x (free f w b)) = z := by
    have delta := (conserve h.1).2.2.2.2
    dsimp only [describe]
    rw [Means.Instant.amounts_iff _ _ _ _ _ _ _ _ h.2.2.2 (by omega)]
    constructor
    · rintro ⟨x,k,seq,e,u⟩
      have g : k = 0 := by simp [Means.admissible] at e; exact e.2
      subst k
      exact ⟨x,seq,by simpa [Means.union] using u⟩
    · rintro ⟨x,seq,u⟩
      exact ⟨x,0,seq,by simp [Means.admissible],by simpa [Means.union] using u⟩
  constructor
  · rintro ⟨r,q,u⟩
    obtain ⟨n,a,b,sl,rfl⟩ := (amount_iff ..).mp q
    obtain ⟨x,c,k⟩ := (law _ _ _ sl).mp u
    exact ⟨n,a,b,x,sl,c,k⟩
  · rintro ⟨n,a,b,x,sl,c,k⟩
    exact ⟨_,(amount_iff ..).mpr ⟨n,a,b,sl,rfl⟩,(law _ _ _ sl).mpr ⟨x,c,k⟩⟩

def row (f : File) (w : World) : Option (List Nat) :=
  match assess f w with
  | some (.amount r) => some (ends r.eligible)
  | _ => none

def inquire (f : File) :=
  ((worlds f.book.facts).mapM (row f)).map (fun lists =>
    Evidence.conclude lists.join (answerAt f.n))

theorem row_iff (f w xs) : row f w = some xs ↔
    ∃ r, assess f w = some (.amount r) ∧ ends r.eligible = xs := by
  cases h : assess f w with
  | none => simp [row,h]
  | some r => cases r <;> simp [row,h]

theorem choices_iff (f : File) (ws : List World) (ls : List (List Nat))
    (h : ws.mapM (row f) = some ls) (u : Nat) :
    u ∈ ls.join ↔ ∃ w ∈ ws, ∃ r, assess f w = some (.amount r) ∧ u ∈ ends r.eligible := by
  induction ws generalizing ls with
  | nil =>
    have : ls = [] := by simpa [List.mapM_nil,Option.pure_def] using h.symm
    simp [this]
  | cons w ws ih =>
    have t : (do let x ← row f w; let y ← ws.mapM (row f); pure (x::y)) = some ls := by
      simpa [List.mapM_cons] using h
    simp only [bind,Option.bind_eq_some,Option.pure_def,Option.some.injEq] at t
    obtain ⟨x,j,y,k,rfl⟩ := t
    obtain ⟨r,g,rfl⟩ := (row_iff ..).mp j
    have joined (l t : List Nat) : u ∈ l ++ t ↔ u ∈ l ∨ u ∈ t := by
      induction l with
      | nil => simp
      | cons p ps z => simp [List.mem_cons,z,or_assoc]
    rw [List.join, joined, ih _ k]
    constructor
    · rintro (m|⟨v,vw,r',q,t⟩)
      · exact ⟨w,by simp,r,g,m⟩
      · exact ⟨v,List.mem_cons_of_mem _ vw,r',q,t⟩
    · rintro ⟨v,p,r',q,t⟩
      rcases List.mem_cons.mp p with e|j
      · subst v; rw [g] at q; cases q; exact Or.inl t
      · exact Or.inr ⟨v,j,r',q,t⟩

theorem decision {f e} (h : inquire f = some e) (b : Bool) :
    e.allows b = true ↔ ∃ w z, Entitled f w z ∧ answerAt f.n z = b := by
  obtain ⟨ls,k,rfl⟩ := Option.map_eq_some'.mp h
  rw [Evidence.conclude_iff]
  constructor
  · rintro ⟨x,p,d⟩
    obtain ⟨w,_,r,g,m⟩ := (choices_iff f _ _ k x).mp p
    obtain ⟨z,a,resp⟩ := (ends_iff ..).mp ⟨x,m,d⟩
    exact ⟨w,z,(reachable_iff ..).mp ⟨r,g,a⟩,resp⟩
  · rintro ⟨w,z,s,d⟩
    obtain ⟨r,g,a⟩ := (reachable_iff ..).mpr s
    obtain ⟨n,i,j,sl,_⟩ := (amount_iff ..).mp g
    obtain ⟨x,m,resp⟩ := (ends_iff ..).mpr ⟨z,a,d⟩
    exact ⟨x,(choices_iff f _ _ k x).mpr ⟨w,(worlds_iff ..).mpr sl.1.2.2.2.1,r,g,m⟩,resp⟩

end Dogma.Assumption.Takeover.InKindNext.Opening
