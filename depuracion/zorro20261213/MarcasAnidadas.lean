/- Para j pasos de anidamiento se construye un lado izquierdo
   elegido de O(32^j) con j+1 terminales distintos desde la fecha cero. -/
import LongitudVentana
namespace MarcasAnidadas
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal InduccionImpares
open PlazoHojas
variable {a b n m i j k u : Nat}

def c (n : Nat) := 24*n+17

inductive Cadena : Nat → Nat → Prop where
  | fin (n : Nat) : Cadena n 0
  | paso {n m j : Nat} : 9*n=32*m+16 → Cadena m j → Cadena n (j+1)

theorem anida (e : 23*n+16=32^j*u) : Cadena n j := by
  induction j generalizing n u with
  | zero => exact .fin _
  | succ j ih =>
    rw [Nat.pow_succ',Nat.mul_assoc] at e
    let m := (9*n-16)/32
    have h : 9*n=32*m+16 := by unfold m; omega
    apply Cadena.paso h
    apply ih (u:=9*u)
    rw [Nat.mul_left_comm]
    omega

theorem levanta (j : Nat) : ∃ u, u<207 ∧ (32^j*u)%207=62 := by
  induction j with
  | zero => exact ⟨62,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨u,_,h⟩ := ih
    refine ⟨(110*u)%207,by omega,?_⟩
    rw [Nat.mul_mod_mod,Nat.pow_succ',Nat.mul_assoc,Nat.mul_left_comm,
      ← Nat.mul_assoc 32 110,Nat.mul_left_comm _ (32*110)]
    rw [Nat.mul_mod (32*110),h]

theorem origen (j : Nat) :
    ∃ n l, Cadena n j ∧ n%9=2 ∧ c n=9*l+2 ∧ Elegido (2*l) ∧ c n≤216*32^j := by
  obtain ⟨u,h,e⟩ := levanta j
  let n := (32^j*u-16)/23
  have q : 23*n+16=32^j*u := by unfold n; omega
  have r : n%9=2 := by omega
  let l := (8*n+5)/3
  have b : c n=9*l+2 := by unfold c l; omega
  refine ⟨n,l,anida q,r,b,?_,?_⟩
  · unfold Elegido IndiceTerminal.Clases
    dsimp
    unfold c at b
    omega
  have z := Nat.mul_le_mul_left (32^j) (show u≤206 by omega)
  unfold c
  omega

theorem tramos (h : 9*n=32*m+16) : Ruta (c n) (c m) ∧
    iterar 5 (c n)=c m ∧ limite (c n)=limite (c m)+5 := by
  let w := 18*n+13
  have a : Baja (c n) w := ramaD n
  have b : Baja w (2*c m) := by
    unfold c w
    exact .inr (.inl ⟨by omega,by omega,by omega⟩)
  have d : Baja (2*c m) (c m) := .inl ⟨by omega,by omega⟩
  refine ⟨TerminalesHuella.unir (uno a) (TerminalesHuella.unir (uno b) (uno d)),?_,?_⟩
  · have r : T (T (c n))=w := by unfold T c w; split <;> split <;> omega
    have t : T (T w)=2*c m := by unfold T c w; split <;> split <;> omega
    change T (T (T (T (T (c n)))))=c m
    rw [r,t]
    exact Salidas.paso _ (by omega)
  have e : (3*c n+1)/4=w := by unfold c w; omega
  have f : (3*w+1)/4=2*c m := by unfold c w; omega
  rw [doble (by unfold c; omega) (by unfold c; omega),e,
    doble (by unfold w; omega) (by unfold w; omega),f,
    par (by unfold c; omega) (by omega),Salidas.paso (x:=2*c m) (c m) (by omega)]

theorem sitios (h : Cadena n j) :
    ∃ f : Nat → Nat, (∀ i, i≤j → f i≤n ∧ Ruta (c n) (c (f i)) ∧
      iterar (5*i) (c n)=c (f i)) ∧
      (∀ i k, i<k → k≤j → f k<f i) ∧ 5*j+2≤limite (c n) := by
  induction h with
  | fin n =>
    refine ⟨fun _ => n,?_,fun i k u v => by omega,?_⟩
    · intro i r
      rw [show i=0 by omega]
      exact ⟨Nat.le_refl _,mismo _,rfl⟩
    rw [doble (by unfold c; omega) (by unfold c; omega)]
    omega
  | @paso n m j e _ ih =>
    obtain ⟨f,g,t,r⟩ := ih
    obtain ⟨q,u,b⟩ := tramos e
    refine ⟨fun i => match i with | 0 => n | l+1 => f l,?_,?_,by omega⟩
    · rintro (_|i) v
      · exact ⟨Nat.le_refl _,mismo _,rfl⟩
      obtain ⟨x,a,l⟩ := g i (by omega)
      refine ⟨by dsimp; omega,TerminalesHuella.unir q a,?_⟩
      rw [show 5*(i+1)=5+5*i by omega,sumar,u]
      exact l
    rintro (_|i) (_|k) y v
    · omega
    · have l := (g k (by omega)).1
      dsimp; omega
    · omega
    exact t i k (by omega) (by omega)

theorem familia (j : Nat) :
    ∃ (l : Nat) (f : Nat → Nat), Elegido (2*l) ∧ 9*l+2≤216*32^j ∧ 5*j+2≤limite (9*l+2) ∧
      (∀ i k, i<k → k≤j → f k<f i) ∧
      ∀ i, i≤j → iterar (5*i+3) (9*l+2)=VisitaFuente.Z (f i) ∧
        ∃ s, Fuente (f i) s ∧ Hoja (9*l+2) s := by
  obtain ⟨n,l,h,_,q,u,b⟩ := origen j
  obtain ⟨f,g,t,r⟩ := sitios h
  refine ⟨l,f,u,by omega,by rwa [← q],t,?_⟩
  intro i v
  obtain ⟨_,a,e⟩ := g i v
  rw [← q,sumar,e]
  obtain ⟨s,w⟩ := hay (a:=16*f i+11) (by omega)
  constructor
  · have z : T (c (f i))=36*f i+26 := Salidas.paso _ (by unfold c; omega)
    rw [abrir,z]
    exact VisitaFuente.dos.mp (.inl rfl)
  exact ⟨s,w,TerminalesHuella.unir a (TerminalesHuella.unir (uno (ramaR _)) w.1),w.2⟩

end MarcasAnidadas
#print axioms MarcasAnidadas.origen
#print axioms MarcasAnidadas.tramos
#print axioms MarcasAnidadas.familia
