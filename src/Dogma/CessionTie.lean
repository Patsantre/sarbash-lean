import Dogma.CessionRace



set_option autoImplicit false
namespace Dogma.Cession.Priority

abbrev Allocation := List (Bool × Bool)

def consensus (test : Move → Option Allocation) : List Move → Option Allocation
  | [] => none
  | x::xs => match test x with
    | none => none
    | some ys => if xs.all (fun y => test y==some ys) then some ys else none

theorem agrees (test l ys) : consensus test l=some ys ↔
    (∃ x, x ∈ l) ∧ ∀ x ∈ l, test x=some ys := by
  cases l with
  | nil => simp [consensus]
  | cons z zs =>
    constructor
    · intro h
      refine ⟨⟨z,.head _⟩,?_⟩
      cases u : test z with
      | none => simp [consensus,u] at h
      | some rs =>
        simp only [consensus,u] at h
        split at h
        · rename_i v
          cases h
          intro x m
          rcases List.mem_cons.mp m with a|a
          · exact a ▸ u
          exact (beq_iff_eq ..).mp (List.all_eq_true.mp v x a)
        contradiction
    rintro ⟨_,w⟩
    have all : zs.all (fun y => test y==some ys)=true :=
      List.all_eq_true.mpr (fun y g => (beq_iff_eq ..).mpr (w y (.tail _ g)))
    simp [consensus,w z (.head _),all]

def allLeaders (v : Voice) (ms : List Move) (p : Paid) (s : Moment) (ns : List Notice) (c : Bool) :=
  if eligible ms p s then
    consensus (fun a => risk v a p.forLater p s ns c) (leading (beforePayment ms p))
  else none

theorem all_iff (v ms p s ns c ys) :
    allLeaders v ms p s ns c=some ys ↔ eligible ms p s=true ∧
      (∃ a, a ∈ leading (beforePayment ms p)) ∧
      ∀ a ∈ leading (beforePayment ms p), risk v a p.forLater p s ns c=some ys := by
  cases e : eligible ms p s <;> simp [allLeaders,e,agrees]

theorem strict (ms x y) (w : x ∈ first ms) (l : y ∈ leading ms) : x=y := by
  obtain ⟨_,i,_,a⟩ := (senior ..).mp w
  obtain ⟨_,j,_,b⟩ := (leading_iff ..).mp l
  by_cases e : x=y
  · exact e
  have t := (a y j e).2
  rcases (b x i (Ne.symm e)).2 with f|f
  · rw [Moment.before_iff] at f; omega
  rw [f.1] at t; omega

theorem oneFirst (v ms p s ns c a) (w : a ∈ first (beforePayment ms p)) :
    allLeaders v ms p s ns c = assessedRisk v ms p s ns c := by
  have h (ys) : allLeaders v ms p s ns c=some ys ↔
      assessedRisk v ms p s ns c=some ys := by
    rw [all_iff,registered]
    constructor
    · rintro ⟨k,_,all⟩
      simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at k
      exact ⟨k.1.1,k.1.2,k.2,a,w,all a (firstLeads _ _ w)⟩
    rintro ⟨i,j,k,x,m,r⟩
    refine ⟨by simp [eligible,i,j,k],⟨a,firstLeads _ _ w⟩,?_⟩
    intro z t
    rw [←strict _ _ _ m t]
    exact r
  cases g : assessedRisk v ms p s ns c with
  | some ys => exact (h ys).mpr g
  | none =>
    cases q : allLeaders v ms p s ns c with
    | none => rfl
    | some ys =>
      have z := (h ys).mp q
      rw [g] at z
      contradiction

theorem actualHolder (v ms p s ns c) (ok : p.toParty ∈ holders (beforePayment ms p)) :
    allLeaders v ms p s ns c=none := by
  cases h : allLeaders v ms p s ns c with
  | none => rfl
  | some ys =>
    obtain ⟨_,_,all⟩ := (all_iff ..).mp h
    obtain ⟨x,i,r⟩ := List.mem_map.mp ok
    have e := all x i
    unfold risk at e
    split at e
    · rename_i u
      obtain ⟨z,_,_,_,_,_,toParty,_⟩ := (trace ..).mp u
      exact False.elim (((rival ..).mp z).2 (r.trans toParty))
    contradiction

namespace Trials
def also (n : Notice) := {n with firstTransfer:=13,about:=tiedSix}
def bundle := [seller,taker 7 12,also seller,also (taker 7 12)]
def group (xs : List Move) (ns := bundle) (p := payment) (c := true) (v := Voice.author) :=
  allLeaders v xs p ⟨15,0⟩ ns c

theorem examples :
    group [x,tiedSix,y]=some [(true,true)] ∧
    group [y,tiedSix,x]=some [(true,true)] ∧
    group [x,tiedSix,y] bundle payment true .alternative=some [(true,false),(false,true)] ∧
    group [x,tiedSix,y] [seller,taker 7 12]=none ∧
    group [x,tiedSix,y] [] payment false=some [(false,false),(true,false),(false,true),(true,true)] ∧
    group [x,{tiedSix with next:=8},y]=none ∧
    group [x,tiedSix,y,again 6] bundle toSix=none ∧
    group [x,y]=atIssue [x,y] payment bundle := by decide
end Trials
end Dogma.Cession.Priority
