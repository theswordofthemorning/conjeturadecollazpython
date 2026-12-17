/- Los desplazamientos de reloj que producen una reunión de T
   coinciden con los pesos de vuelta alcanzables en la lista. -/
import RelojComun
namespace PeriodoTerminal
open Salidas PesoFlechas PesoPrefijo ListaTerminales RelojComun

def sumarHora (p : Punto) (d : Nat) : Punto := (p.1,p.2+d)
def Encuentro (p q : Punto) :=
  ∃ t, Avance libre p t ∧ Avance libre q t
def Retorno (x d : Nat) :=
  ∃ m n, iterar m x=iterar n x ∧ pares x m+d=pares x n
def Vuelta (x d : Nat) :=
  ∃ p, Avance libre (inicio x) p ∧ Avance libre p (sumarHora p d)

variable {x y i j d : Nat} {p q : Punto}

theorem moverI (x i d : Nat) : sumarHora (I x i) d=I x (i+d) := by
  simp only [sumarHora,I,Nat.add_right_comm i (A x) d]

theorem desplazar (w : Avance libre p q) (d : Nat) :
    Avance libre (sumarHora p d) (sumarHora q d) := by
  induction w with
  | cero => exact .cero
  | uno i =>
    change Avance libre (1,i+d) (1,i+1+d)
    rw [Nat.add_right_comm]
    exact .uno _
  | @arco n s i u f =>
    rw [moverI,Nat.add_right_comm i 1 d]
    exact .arco (i+d) u f
  | suma _ _ a b => exact .suma a b

theorem avanzar (g : 0<x) (i n : Nat) :
    Avance libre (I x i) (I (iterar n x) (i+pares x n)) := by
  have w := desplazar (quitar (dentro g (Nat.le_refl n)).1) i
  unfold inicio at w
  rwa [moverI,moverI,Nat.zero_add,Nat.add_comm (pares x n) i] at w

theorem equivalencia (gx : 0<x) (gy : 0<y) :
    Comun (x,i) (y,j) ↔ Encuentro (I x i) (I y j) := by
  constructor
  · rintro ⟨m,n,e⟩
    have a : iterar m x=iterar n y := congrArg Prod.fst e
    have b : i+pares x m=j+pares y n := congrArg Prod.snd e
    have h := avanzar gx i m
    rw [a,b] at h
    exact ⟨_,h,avanzar gy j n⟩
  rintro ⟨_,p,q⟩
  exact unir (unir (inicioComun gx i) (trasladar p))
    (vuelta (unir (inicioComun gy j) (trasladar q)))

theorem comparar : Encuentro p (sumarHora p d) ↔
    ∃ t, Avance libre p t ∧ Avance libre t (sumarHora t d) := by
  constructor
  · rintro ⟨t,h,g⟩
    exact ⟨t,h,(recortar g (desplazar h d) (Nat.le_add_right t.2 d)).2⟩
  rintro ⟨t,h,g⟩
  exact ⟨_,.suma h g,desplazar h d⟩

theorem espectro (g : 0<x) : Retorno x d ↔ Vuelta x d := by
  have q : Retorno x d ↔ Comun (x,0) (x,d) := by
    constructor
    · rintro ⟨m,n,f,k⟩
      exact ⟨n,m,by simp only [mover,Nat.zero_add,f,k,Nat.add_comm d (pares x m)]⟩
    rintro ⟨n,m,j⟩
    have f : iterar n x=iterar m x := congrArg Prod.fst j
    have l : 0+pares x n=d+pares x m := congrArg Prod.snd j
    exact ⟨m,n,f.symm,by omega⟩
  rw [q,equivalencia g g,← Nat.zero_add d,← moverI,comparar,Nat.zero_add]
  rfl

end PeriodoTerminal
#print axioms PeriodoTerminal.avanzar
#print axioms PeriodoTerminal.equivalencia
#print axioms PeriodoTerminal.comparar
#print axioms PeriodoTerminal.espectro
