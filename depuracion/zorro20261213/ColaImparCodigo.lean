/- El extremo de los bloques admite una cola impar sin hojas nuevas.
   Las dos ramas de la fecha de entrada se acotan por separado. -/
import FechaElegida
namespace ColaImparCodigo
open Salidas VecinasPrefijo TerminalesHuella FechasTerminales BloquesCodigo
variable {s t a u j i n : Nat}

theorem quieto (g : a%2=0 ∨ a%4=1 ∨ a%16=15) (h : Hoja (T a) t) :
    Hoja a t := by
  by_cases p : a=0
  · subst a
    exact h
  exact Classical.byContradiction fun l => by
    have := ocho (by omega) (show Nueva a from ⟨t,h,l⟩)
    omega

theorem racha (e : a+1=8*2^j*u) (v : i≤j) (h : Hoja (iterar i a) t) :
    Hoja a t := by
  induction i generalizing a j u with
  | zero => exact h
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      rw [Nat.pow_succ',← Nat.mul_assoc 8 2,Nat.mul_assoc (8*2)] at e
      have p : T a+1=8*2^j*(3*u) := by
        rw [Nat.mul_assoc 8,Nat.mul_left_comm (2^j) 3,← Nat.mul_assoc 8]
        unfold T
        split <;> omega
      rw [show i+1=1+i by omega,sumar 1] at h
      exact quieto (by omega) (ih p (by omega) h)

theorem mitad (p : s%16=15) (r : s%3=0) (h : Hoja s t) :
    t=s ∨ t=s/2 := by
  by_cases b : Terminal s
  · exact Or.inl (fijo b h)
  obtain ⟨c,q⟩ := Classical.not_forall.mp b
  obtain ⟨y,w,v⟩ := abrir (Classical.byContradiction q) h
  rcases w with w|w|w|⟨_,_,rfl,F,f,z⟩
  all_goals try omega
  obtain ⟨G,g,_⟩ := VecinasPrefijo.existe (s/2)
  have u : FinImpar s (3*G) := by
    obtain ⟨d,m,e,o,rfl⟩ := g
    refine ⟨d+1,m,?_,o,?_⟩
    · rw [Nat.pow_succ',Nat.mul_assoc]; omega
    rw [Nat.pow_succ',Nat.mul_assoc]
  have := unico f u
  exact Or.inr (fijo ((clase (by omega)).mpr (Or.inr ⟨by omega,G,g,by omega⟩)) v)

theorem parUnico (p : a%3≠2) (g : a%2=0) (h : Hoja a t) : Hoja (a/2) t := by
  obtain ⟨y,w,v⟩ := abrir (b:=a/2) (Or.inl ⟨g,rfl⟩) h
  unfold Baja at w
  rwa [show a/2=y by omega]

theorem derecha (p : s%16=15) (r : s%3=0) (h : Hoja (4*s+1) t) :
    t=s ∨ t=s/2 := by
  have d : Baja (4*s+1) (3*s+1) := Or.inr (Or.inl ⟨by omega,by omega,by omega⟩)
  obtain ⟨y,w,v⟩ := abrir d h
  unfold Baja at w
  apply mitad p r
  rcases (show y=2*s ∨ y=3*s+1 by omega) with rfl|rfl
  · simpa using parUnico (by omega) (by omega) v
  apply quieto (by omega)
  rw [show T s=(3*s+1)/2 by unfold T; split <;> omega]
  exact parUnico (by omega) (by omega) v

theorem cinco (e : 9*n=32*(2^j*u)+1) (v : i≤5+j)
    (h : Hoja (iterar i (nodo n)) t) : Hoja (nodo n) t := by
  have c : n%32=25 := by omega
  let x := nodo n
  have p : x=24*n-7 := rfl
  have a : T x=36*n-10 := by unfold T; split <;> omega
  have b : T (T x)=18*n-5 := by rw [a]; unfold T; split <;> omega
  have d : T (T (T x))=27*n-7 := by rw [b]; unfold T; split <;> omega
  have f : T (T (T (T x)))=(27*n-7)/2 := by rw [d]; unfold T; split <;> omega
  have k : iterar 5 x+1=8*2^j*(3*u) := by
    change T (T (T (T (T x))))+1=_
    rw [f,Nat.mul_assoc 8,Nat.mul_left_comm (2^j) 3,← Nat.mul_assoc 8]
    unfold T
    split <;> omega
  have l (m : Nat) (q : m<5) :
      iterar m x%2=0 ∨ iterar m x%4=1 ∨ iterar m x%16=15 := by
    rcases (show m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp only [iterar] <;> omega
  have y (m : Nat) (q : m≤5) (w : Hoja (iterar m x) t) : Hoja x t := by
    induction m with
    | zero => exact w
    | succ m ih =>
      rw [sumar] at w
      exact ih (by omega) (quieto (l m q) w)
  by_cases q : i≤5
  · exact y i q h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 5≤i)
  rw [sumar] at h
  exact y 5 (by omega) (racha k (by omega) h)

theorem extremo (e : 9*n=32*(2^j*u)+1) (r : n%3=0) (v : i≤5+j)
    (h : Hoja (iterar i (nodo n)) t) : 9*n≤4*t+5 := by
  have g := cinco e v h
  rw [show nodo n=24*(n-1)+17 by unfold nodo; omega] at g
  rcases (SalidaTerminal.divide _ _).mp g with b|b
  · unfold FuenteTerminal.Fuente at b
    rw [show 16*(n-1)+11=16*n-5 by omega] at b
    have f : FinImpar (16*n-5) (9*(4*n-1)) := ⟨2,4*n-1,by omega,by omega,by omega⟩
    have q : Terminal (16*n-5) := (clase (by omega)).mpr
      (Or.inr ⟨by omega,_,f,by omega⟩)
    rw [fijo q b]
    omega
  let s := (9*n-3)/2
  have p : s%16=15 ∧ s%3=0 := by unfold s; omega
  rw [show 18*(n-1)+13=4*s+1 by unfold s; omega] at b
  have := derecha p.1 p.2 b
  unfold s at this
  omega
end ColaImparCodigo
#print axioms ColaImparCodigo.racha
#print axioms ColaImparCodigo.derecha
#print axioms ColaImparCodigo.cinco
#print axioms ColaImparCodigo.extremo
