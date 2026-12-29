import Dogma.PromiseMarked

set_option autoImplicit false
namespace Dogma.Personal.Routes.Choice.Path.Marked
open Promise Secondary.Means Tape

def proceed (c : Cover) (k : Packet) (t : Moment) (es : List (Item Note))
    (row : Source × Option Nat) : Outcome :=
  ⟨row.1,row.2,hear (selected c row.1) k t es⟩

def byPact (c : Cover) (k : Packet) (v : Reading) (e : Evidence)
    (t : Moment) (es : List (Item Note)) :=
  (written c k v e).map (List.map (proceed c k t es))

theorem routed (c k t es) (xs : List (Source × Option Nat)) (s n a) :
    Outcome.mk s n a ∈ xs.map (proceed c k t es) ↔
      (s,n) ∈ xs ∧ hear (selected c s) k t es=a := by
  simp only [List.mem_map,proceed,Outcome.mk.injEq]
  constructor
  · rintro ⟨⟨s,n⟩,p,rfl,rfl,r⟩;exact ⟨p,r⟩
  rintro ⟨p,r⟩;exact ⟨_,p,rfl,rfl,r⟩

theorem separateMode (c k t es s n b)
    (h : (proceed c k t es (s,n)).solidarity=some b) : s=.regular := by
  obtain ⟨_,_,r,_⟩ := (allowed ..).mp h
  cases s <;> simp [selected,mode] at r ⊢

theorem contractTape (c k v e t es s n b) :
    (∃ ys, byPact c k v e t es=some ys ∧ Outcome.mk s n (some b) ∈ ys) ↔
      (∃ xs, written c k v e=some xs) ∧ e.allows false=true ∧ s=.regular ∧
      c.guaranty.route=.solidary ∧ dueNow .regular v c k=n ∧
      hear (selected c .regular) k t es=some b := by
  simp only [byPact,Option.map_eq_some']
  constructor
  · rintro ⟨_,⟨xs,h,rfl⟩,z⟩
    obtain ⟨m,a⟩ := (routed ..).mp z
    have exactMode := separateMode c k t es s n b a
    subst s
    obtain ⟨_,⟨j,g,r⟩,u⟩ := (agreement _ _ _ _ _ _ _ h).mp m
    simp at r
    exact ⟨⟨_,h⟩,r.1 ▸ g,rfl,r.2,u,a⟩
  rintro ⟨⟨xs,h⟩,g,rfl,rt,r,a⟩
  have legalForm : contract c.guaranty.formation=true := by
    simp only [written] at h
    split at h <;> try contradiction
    rename_i ok
    simp only [Bool.and_eq_true,and_assoc] at ok
    exact ok.1
  exact ⟨_,⟨_,h,rfl⟩,(routed ..).mpr
    ⟨(agreement _ _ _ _ _ _ _ h).mpr
      ⟨legalForm,⟨false,g,Or.inr (Or.inr ⟨rfl,rfl,rt⟩)⟩,r⟩,a⟩⟩

theorem limit (c k v e t es n b)
    (h : ∃ ys, byPact c k v e t es=some ys ∧ Outcome.mk .regular n (some b) ∈ ys) :
    n=some (amount (prepare c k.debt k.cut) k.debt.due) ∧
    b.debt.face + incoming (entries t es)=k.debt.due+b.excessD+b.excessP := by
  obtain ⟨_,_,_,rt,h0,h1⟩ := (contractTape ..).mp h
  have eq : selected c .regular=c := by simp [selected,mode,← rt]
  rw [eq] at h1
  obtain ⟨r,g,_⟩ := (allowed ..).mp h1
  have l := (recover_iff ..).mp g
  exact ⟨by rw [← h0];simp [dueNow,g,l.2.2],(conserved _ _ _ _ _ h1).1⟩
end Dogma.Personal.Routes.Choice.Path.Marked
