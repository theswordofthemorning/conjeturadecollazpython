/- Aristas y cortes que resuelven los cinco retrasos del contacto. -/
import RaicesGrafo

namespace CincoContactos
open Salidas GrafoAnteriores FalloMenor RaicesGrafo

def Sitio (k a : Nat) := ∃ l, l≤k ∧ Lado l a

theorem acceso {k H a b i j : Nat} (u : Sitio k a) (v : Sitio k b)
    (p : i≤H) (q : j≤H) (f : iterar i a=iterar j b) : Conecta k H a b := by
  obtain ⟨l,g,r⟩ := u
  obtain ⟨m,e,s⟩ := v
  have h := Conecta.tramo g p r
  rw [f] at h
  exact h.sumar (Conecta.tramo e q s).invertir

theorem bajo {k H a i : Nat} (u : Sitio k a) (p : i≤H) (e : 0<iterar i a)
    (f : 12*(iterar i a+1)≤9*k+2) : BajoEnRed k H a := by
  obtain ⟨l,g,r⟩ := u
  exact ⟨_,Conecta.tramo g p r,e,f⟩

theorem porArista {k H a b : Nat} (e : Conecta k H a b)
    (f : BajoEnRed k H b) : BajoEnRed k H a := by
  obtain ⟨z,q,r,t⟩ := f
  exact ⟨z,e.sumar q,r,t⟩

theorem apoyo {k H a m i j t : Nat} (u : Sitio k a) (v : m<k)
    (p : i≤H) (q : j≤H) (f : iterar i a=iterar j (81*m+20))
    (g : t≤H) (e : 0<iterar t (9*m+2)) (z : 12*(iterar t (9*m+2)+1)≤9*k+2) :
    BajoEnRed k H a := by
  have w := Nat.le_of_lt v
  have r := acceso u ⟨m,w,Or.inr rfl⟩ p q f
  apply porArista (r.sumar (Conecta.previo v).invertir)
  exact bajo ⟨m,w,Or.inl rfl⟩ g e z

def Dos (k H : Nat) := BajoEnRed k H (9*k+2) ∧ BajoEnRed k H (81*k+20)

theorem paso {k H : Nat} (p : Dos k H) (h : Antes (9*k+2)) : Bien k :=
  GrafoAnteriores.paso h (Or.inr p)

theorem indice1221447 : Dos 1221447 29 := by
  constructor
  · exact bajo (i:=23) ⟨1221447,by decide,Or.inl rfl⟩ (by decide) (by decide +kernel) (by decide +kernel)
  · have r := acceso (H:=29) (k:=1221447) (a:=98937227) (b:=8804351) (i:=26) (j:=13)
      ⟨1221447,by decide,Or.inr rfl⟩ ⟨978261,by decide,Or.inl rfl⟩ (by decide) (by decide) (by decide +kernel)
    apply porArista r
    exact apoyo (m:=92963) (i:=29) (j:=5) (t:=0) ⟨978261,by decide,Or.inl rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms indice1221447

theorem indice1505305 : Dos 1505305 39 := by
  constructor
  · exact bajo (i:=7) ⟨1505305,by decide,Or.inl rfl⟩ (by decide) (by decide +kernel) (by decide +kernel)
  · have r := acceso (H:=39) (k:=1505305) (a:=121929725) (b:=11430911) (i:=26) (j:=21)
      ⟨1505305,by decide,Or.inr rfl⟩ ⟨1270101,by decide,Or.inl rfl⟩ (by decide) (by decide) (by decide +kernel)
    apply porArista r
    exact apoyo (m:=652497) (i:=39) (j:=0) (t:=14) ⟨1270101,by decide,Or.inl rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms indice1505305

theorem indice1583331 : Dos 1583331 26 := by
  constructor
  · have r := acceso (H:=26) (k:=1583331) (a:=14249981) (b:=5343743) (i:=3) (j:=0)
      ⟨1583331,by decide,Or.inl rfl⟩ ⟨593749,by decide,Or.inl rfl⟩ (by decide) (by decide) (by decide +kernel)
    apply porArista r
    exact apoyo (m:=380858) (i:=26) (j:=0) (t:=2) ⟨593749,by decide,Or.inl rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  · exact apoyo (m:=75231) (i:=25) (j:=0) (t:=0) ⟨1583331,by decide,Or.inr rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms indice1583331

theorem indice1629095 : Dos 1629095 36 := by
  constructor
  · have r := acceso (H:=36) (k:=1629095) (a:=14661857) (b:=12370943) (i:=5) (j:=0)
      ⟨1629095,by decide,Or.inl rfl⟩ ⟨1374549,by decide,Or.inl rfl⟩ (by decide) (by decide) (by decide +kernel)
    apply porArista r
    exact apoyo (m:=330637) (i:=36) (j:=7) (t:=13) ⟨1374549,by decide,Or.inl rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
  · exact apoyo (m:=696651) (i:=25) (j:=0) (t:=4) ⟨1629095,by decide,Or.inr rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms indice1629095

theorem indice1913667 : Dos 1913667 30 := by
  constructor
  · exact bajo (i:=10) ⟨1913667,by decide,Or.inl rfl⟩ (by decide) (by decide +kernel) (by decide +kernel)
  · have r := acceso (H:=30) (k:=1913667) (a:=155007047) (b:=15518207) (i:=27) (j:=11)
      ⟨1913667,by decide,Or.inr rfl⟩ ⟨1724245,by decide,Or.inl rfl⟩ (by decide) (by decide) (by decide +kernel)
    apply porArista (r.sumar (Conecta.previo (by decide : 1724245<1913667)))
    exact apoyo (m:=737340) (i:=30) (j:=5) (t:=9) ⟨1724245,by decide,Or.inr rfl⟩ (by decide)
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)

#print axioms indice1913667

#print axioms paso
end CincoContactos
