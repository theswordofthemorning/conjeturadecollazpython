/- Las visitas a 20 módulo 27 a partir de la segunda fecha
   codifican exactamente los terminales mayores que uno accesibles. -/
import VisitaFuente
namespace VisitaFuente
open Salidas VecinasPrefijo TerminalesHuella FuenteTerminal TrasladoBajadas
open RetornoFuente
variable {a b x s t n m i j : Nat}

def Z (n : Nat) := 27*n+20

theorem dos : Previa n a ↔ T (T a)=Z n := by
  unfold Previa Z T
  split <;> split <;> omega

theorem recupera (p : Fuente n s) (h : Previa n a) : Hoja a s := by
  have q : Hoja (24*n+17) s := FechasTerminales.paso (ramaR n) p
  rcases h with rfl|rfl
  · exact FechasTerminales.paso (.inr (.inr (.inl ⟨by omega,by omega⟩))) q
  have u := FechasTerminales.paso (RelojFuente.vertical n) q
  have v : Hoja (72*n+53) s :=
    FechasTerminales.paso (.inr (.inr (.inl ⟨by omega,by omega⟩))) u
  exact FechasTerminales.paso (.inr (.inr (.inl ⟨by omega,by omega⟩))) v

theorem preciso (p : Fuente n s) :
    Alcanza x s ↔ ∃ i, iterar (i+2) x=Z n := by
  constructor
  · rintro ⟨i,r⟩
    obtain ⟨j,q⟩ := hoja p ⟨r,p.2⟩
    refine ⟨i+j,?_⟩
    rw [sumar (i+j) 2,sumar i j]
    exact dos.mp q
  rintro ⟨i,q⟩
  rw [sumar i 2] at q
  exact ⟨i,(recupera p (dos.mpr q)).1⟩

theorem orden (p : Fuente m t) :
    Acceso (18*n+13) t ↔ ∃ i, iterar (i+1) (Z n)=Z m := by
  have e : T (18*n+13)=Z n := Salidas.paso _ (by unfold Z; omega)
  rw [exacto (by omega : 0<18*n+13),and_iff_left p.2,preciso p]
  constructor
  · rintro ⟨i,h⟩
    rw [abrir,e] at h
    exact ⟨i,h⟩
  rintro ⟨i,h⟩
  exact ⟨i,by rw [abrir,e]; exact h⟩

def Periodico (a : Nat) := ∃ i, iterar (i+1) a=a

theorem periodo (p : Fuente n s) :
    Alcanza (18*n+13) s ↔ Periodico (Z n) := by
  have q := orden (n:=n) p
  rw [exacto (by omega : 0<18*n+13),and_iff_left p.2] at q
  exact q

theorem criterioZ : (∃ x, 0<x ∧ Ciclica x) ↔ ∃ n, Periodico (Z n) := by
  rw [criterio]
  constructor
  · rintro ⟨n,s,p,h⟩
    exact ⟨n,(periodo p).mp h⟩
  rintro ⟨n,h⟩
  obtain ⟨s,p⟩ := hay (a:=16*n+11) (by omega)
  exact ⟨n,s,p,(periodo p).mpr h⟩

end VisitaFuente
#print axioms VisitaFuente.recupera
#print axioms VisitaFuente.preciso
#print axioms VisitaFuente.orden
#print axioms VisitaFuente.periodo
#print axioms VisitaFuente.criterioZ
