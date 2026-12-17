/- Una banda de reuniones que no toca los índices iniciales. -/
import SieteRelojes

namespace Banda
open Salidas Copa TresUnos SaltoTrece

def Une (a b : Nat) := Junta (2*a-1) (2*b-1)

theorem Une.inv {a b : Nat} (h : Une a b) : Une b a := vuelta h

theorem Une.encadena {a b c : Nat} (h : Une a b) (g : Une b c) : Une a c :=
  trans h g

theorem identidad (a : Nat) : Une a a := ⟨0,0,rfl⟩

def Hipotesis (Y : Nat) : Prop :=
  ∀ n, Y≤n → n≤384*Y → Une n (2*n)

theorem doble_triple (n : Nat) (hn : 0<n) : Une (2*n) (3*n) := by
  refine ⟨1,0,?_⟩
  simp only [iterar]
  rw [paso (2*(3*n)-1) (by omega)]

theorem baja (n : Nat) (hn : 0<n) : Une (4*n-1) n := by
  refine ⟨3,1,?_⟩
  simp only [iterar]
  rw [paso (x:=2*(4*n-1)-1) (12*n-4) (by omega), paso (x:=12*n-4) (6*n-2) (by omega),
      paso (3*n-1) (by omega), paso (3*n-1) (by omega)]

theorem sube (n : Nat) : Une (4*n+1) (3*n+1) := by
  refine ⟨2,0,?_⟩
  simp only [iterar]
  rw [paso (x:=2*(4*n+1)-1) (12*n+2) (by omega),paso (2*(3*n+1)-1) (by omega)]

theorem dos {Y a b : Nat} (h : Hipotesis Y)
    (hc : Y≤a ∧ a≤384*Y ∧ b=2*a) : Une a b := by
  rw [hc.2.2]
  exact h a hc.1 hc.2.1

theorem tres {Y a b : Nat} (h : Hipotesis Y)
    (hc : 0<a ∧ Y≤a ∧ a≤384*Y ∧ b=3*a) : Une a b := by
  rw [hc.2.2.2]
  exact (h a hc.2.1 hc.2.2.1).encadena (doble_triple a hc.1)

theorem cambio {a b : Nat} (c : Nat) (hc : 0<c ∧ a=2*c ∧ b=3*c) :
    Une a b := by rw [hc.2.1,hc.2.2]; exact doble_triple c hc.1

theorem menos {a b : Nat} (hc : 0<a ∧ b=4*a-1) : Une a b := by
  rw [hc.2]; exact (baja a hc.1).inv

theorem mas {a b : Nat} (c : Nat) (hc : a=4*c+1 ∧ b=3*c+1) :
    Une a b := by rw [hc.1,hc.2]; exact sube c

def Impares (Y : Nat) : Prop :=
  ∀ n, n%2=1 → Y≤n → n≤8192*Y → Une n (2*n)

theorem dosImpar {Y a b : Nat} (h : Impares Y)
    (hc : a%2=1 ∧ Y≤a ∧ a≤8192*Y ∧ b=2*a) : Une a b := by
  rw [hc.2.2.2]
  exact h a hc.1 hc.2.1 hc.2.2.1

theorem tresImpar {Y a b : Nat} (h : Impares Y)
    (hc : a%2=1 ∧ Y≤a ∧ a≤8192*Y ∧ b=3*a) : Une a b := by
  rw [hc.2.2.2]
  exact (h a hc.1 hc.2.1 hc.2.2.1).encadena (doble_triple a (by omega))

end Banda
