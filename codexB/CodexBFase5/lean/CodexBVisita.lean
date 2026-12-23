import CodexBIdentidad

/- Codex B · Del primer encuentro con un positivo menor, con reloj del socio
   libre, a una arista identificada por el mínimo de los orígenes. -/
namespace CodexBVisita
open Salidas UnSigno CodexBIdentidad
variable {x y z h i : ℕ}

def Primera (x h : ℕ) : Prop :=
  visita x (iterar h x) ∧ ∀ i<h, ¬visita x (iterar i x)

theorem propio (y : ℕ) : owner y≤y := least ⟨0,rfl⟩

theorem tramite (x h : ℕ) : owner (iterar h x) ≤ x := least ⟨h,rfl⟩

theorem luego (z : ℕ) : owner (T z) ≤ owner z := nonincreasing z 1

theorem antes (x : ℕ) (p : i ≤ h) : owner (iterar h x) ≤ owner (iterar i x) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le p
  rw [sumar]
  exact nonincreasing _ _

theorem paso (x i : ℕ) : iterar (i+1) x = T (iterar i x) :=
  sumar i 1 x

theorem exacta (hx : 0<x) :
    Primera x (i+1) ↔ owner (iterar i x)=x ∧ owner (T (iterar i x))<x := by
  have a := BasesPadres.positivo i x hx
  constructor
  · rintro ⟨p,q⟩
    have g := (first x _ (BasesPadres.positivo (i+1) x hx)).mp p
    rw [paso] at g
    exact ⟨le_antisymm (tramite _ _) (le_of_not_gt (fun h => q i (by omega) ((first x _ a).mpr h))),g⟩
  · rintro ⟨p,q⟩
    refine ⟨(first x _ (BasesPadres.positivo _ x hx)).mpr (by rw [paso];exact q),?_⟩
    intro j e v
    have r := (first x _ (BasesPadres.positivo j x hx)).mp v
    have := antes x (show j≤i by omega)
    omega

theorem unica (a : Primera x h) (b : Primera x i) : h=i := by
  rcases lt_trichotomy h i with c|c|c
  · exact False.elim (b.2 _ c a.1)
  · exact c
  exact False.elim (a.2 _ c b.1)

theorem arista (hy : 0<y) (g : owner (T y)<owner y) :
    ∃ i, iterar i (owner y)=y ∧ Primera (owner y) (i+1) := by
  obtain ⟨i,e⟩ := reaches y
  exact ⟨i,e,(exacta (positive hy)).mpr (by rw [e];exact ⟨rfl,g⟩)⟩

theorem inyectiva (hy : 0<y) (hz : 0<z) (g : owner (T y)<owner y)
    (k : owner (T z)<owner z) (q : owner y=owner z) : y=z := by
  obtain ⟨i,e,r⟩ := arista hy g
  obtain ⟨j,f,s⟩ := arista hz k
  rw [q] at e r
  have h : i=j := Nat.succ.inj (unica r s)
  rw [h,f] at e
  exact e.symm

theorem trito (p : x%2=1) (i : ℕ) : iterar (i+1) x%3≠0 := by
  induction i with
  | zero => change T x%3≠0;unfold T;split <;> omega
  | succ i ih => rw [paso];unfold T;split <;> omega

theorem tres (a : y%3=0) : owner y=y := by
  apply le_antisymm (propio y)
  obtain ⟨i,e⟩ := reaches y
  have asc {n : ℕ} (j : iterar n (owner y)%3=0) : iterar n (owner y)≤owner y := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [paso] at j ⊢
      unfold T at j ⊢
      split_ifs at * <;> omega
  have u := asc (n:=i) (by rw [e,a])
  rwa [e] at u

theorem fecha_cero (hx : 0<x) : Primera x 0 ↔ owner x<x := by
  exact ⟨fun h=>(first x x hx).mp h.1,
    fun g=>⟨(first x x hx).mpr g,fun i hi=>False.elim (Nat.not_lt_zero i hi)⟩⟩

theorem alguna (hx : 0<x) : (∃ i, Primera x (i+1)) ↔
    owner x=x ∧ ∃ i, visita x (iterar i x) := by
  constructor
  · rintro ⟨i,p⟩
    have g := ((exacta hx).mp p).1
    have a := nonincreasing x i
    exact ⟨le_antisymm (propio x) (by omega),i+1,p.1⟩
  rintro ⟨p,q⟩
  classical
  have e : Primera x (Nat.find q) := ⟨Nat.find_spec q,fun _ h=>Nat.find_min q h⟩
  cases h : Nat.find q with
  | zero =>
    rw [h] at e
    have a := (fecha_cero hx).mp e
    omega
  | succ i => exact ⟨i,h ▸ e⟩

end CodexBVisita

#print axioms CodexBVisita.exacta
#print axioms CodexBVisita.arista
#print axioms CodexBVisita.inyectiva
#print axioms CodexBVisita.trito
#print axioms CodexBVisita.tres
#print axioms CodexBVisita.alguna
