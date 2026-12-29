import Dogma.SignatureUseTests
import Dogma.CommonReading


set_option autoImplicit false
namespace Dogma.Faith.Negotiations.SignatureUse
open Interest (File Admissible)
open CommonReading (Verdict)

def assessAll (f : File) (s : Bool) : Option (Verdict Bool) :=
  (evaluate f s).map fun rows => CommonReading.ask (reproaches rows) some

def Grounded (f : File) (s b : Bool) :=
  ∃ h d r v, Together f s h d r v ∧ v.reproach=b

private theorem joined (b : Bool) (xs ys : List Bool) :
    b ∈ xs ++ ys ↔ b ∈ xs ∨ b ∈ ys := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih,or_assoc]

theorem member {x : Bool} {rs : List Row} :
    x ∈ reproaches rs ↔ ∃ r ∈ rs, x ∈ r.outcomes.map Outcome.reproach := by
  induction rs with
  | nil => simp [reproaches,List.bind]
  | cons r rs ih =>
    change x ∈ r.outcomes.map Outcome.reproach ++ reproaches rs ↔ _
    simp only [joined,ih,List.mem_cons]
    constructor
    · rintro (m|⟨q,j,k⟩)
      · exact ⟨r,.inl rfl,m⟩
      · exact ⟨q,.inr j,k⟩
    · rintro ⟨q,h,z⟩
      rcases h with rfl|w
      · exact .inl z
      · exact .inr ⟨q,w,z⟩

theorem row_iff {f s rows} (h : evaluate f s=some rows) (b) :
    b ∈ reproaches rows ↔ Grounded f s b := by
  constructor
  · intro m
    obtain ⟨⟨a,d,r,o⟩,k,z⟩ := member.mp m
    obtain ⟨x,w,c⟩ := List.mem_map.mp z
    exact ⟨a,d,r,x,⟨rows,o,h,k,w⟩,c⟩
  · rintro ⟨i,d,r,v,⟨ys,o,n,k,w⟩,rfl⟩
    cases Option.some.inj (n.symm.trans h)
    exact member.mpr ⟨⟨i,d,r,o⟩,k,List.mem_map.mpr ⟨v,w,rfl⟩⟩

theorem uniform (f s b) :
    assessAll f s=some (.one b) ↔ Grounded f s b ∧ ∀ c, Grounded f s c → c=b := by
  cases e : evaluate f s with
  | none =>
    have no : ¬ Grounded f s b := by
      rintro ⟨_,_,_,_,⟨_,_,l,_⟩,_⟩
      rw [e] at l
      contradiction
    simp [assessAll,no,e]
  | some rows =>
    rw [assessAll,e,Option.map,Option.some.injEq,CommonReading.one]
    simp only [row_iff e,Option.some.injEq]
    exact ⟨fun ⟨⟨a,h⟩,g⟩ => ⟨g a h ▸ h,g⟩,fun ⟨h,g⟩ => ⟨⟨b,h⟩,g⟩⟩

theorem contested (f s) :
    assessAll f s=some .differs ↔ Grounded f s true ∧ Grounded f s false := by
  cases e : evaluate f s with
  | none =>
    have no : ¬ Grounded f s true := by
      rintro ⟨_,_,_,_,⟨_,_,l,_⟩,_⟩
      rw [e] at l
      contradiction
    simp [assessAll,no,e]
  | some rows =>
    rw [assessAll,e,Option.map,Option.some.injEq,CommonReading.differs]
    simp only [row_iff e]
    constructor
    · rintro ⟨_,a,h,b,k,n⟩
      cases a <;> cases b <;> first | exact ⟨h,k⟩ | exact ⟨k,h⟩ | exact False.elim (n rfl)
    · rintro ⟨h,k⟩
      exact ⟨(fun _ _ x => nomatch x), true,h,false,k,by decide⟩

theorem noWorld (f s) :
    assessAll f s=some .empty ↔ Admissible f ∧ ∀ b, ¬ Grounded f s b := by
  cases e : evaluate f s with
  | none =>
    have n : ¬ Admissible f := by
      intro h
      rw [evaluate,if_pos ((Interest.usable_iff ..).mpr h)] at e
      contradiction
    simp [assessAll,e,n]
  | some rows =>
    have h : Admissible f := by
      unfold evaluate at e
      split at e
      · rename_i u
        exact (Interest.usable_iff ..).mp u
      contradiction
    rw [assessAll,e,Option.map,Option.some.injEq,CommonReading.empty,and_iff_right h]
    simp only [←row_iff e]
    cases reproaches rows with
    | nil => simp
    | cons a xs =>
      constructor
      · intro n; contradiction
      · intro h; exact False.elim (h a (.head _))

namespace Control
open Interest.Tests (page laterUse innocent)
open Tests (withUse noEntry noGain simultaneousSigning)
open TextTrials (words)
theorem evidence :
    assessAll page true=some (.one true) ∧ assessAll noGain true=some (.one false) ∧
    assessAll noEntry true=some (.one false) ∧
    assessAll (withUse {laterUse with ownAdvantage:=.unknown}) true=some .differs ∧
    assessAll (withUse {laterUse with ownAdvantage:=.conflict}) true=some .empty ∧
    assessAll {page with clause:={words with intention:=.conflict}} true=some .empty ∧
    assessAll simultaneousSigning true=none ∧
    assessAll innocent true=some (.one false) ∧ assessAll innocent false=some (.one true) := by
  repeat' first | apply And.intro | rfl

end Control
end Dogma.Faith.Negotiations.SignatureUse
