/- Certificar la flecha de una activación con búsquedas finitas.
   La rama de salida puede resolverse al llegar a un valor menor. -/
import CorteInverso
namespace FlechaLocal
open Salidas PrimeraMarca EsperaMarcas CorteInverso FuenteTerminal
open TechoTerminal MinimosTecho SaltoMinimo PrecioMinimo NacimientoTecho
variable {n M s a b h j k x y : Nat}

def Certifica (M h k a : Nat) :=
  ¬Rastro M h k ∧ 0<a ∧ a≤M ∧ (∃ i, i<h ∧ Fecha M a k i) ∧
  ∀ y, 0<y → y<a → ∀ i, i<h → ¬Fecha M y k i

def Menor (M x a : Nat) := Red M x a ∧ ∀ y, Red M a y → a≤y

theorem minimo (p : Certifica M h k a) (g : 0<x) (u : x≤M) (v : Primera M x k) :
    Menor M x a := by
  obtain ⟨r,d,t,⟨i,_,z⟩,q⟩ := p
  have w : Primera M a k := ⟨i,z⟩
  refine ⟨misma v w g u d t,fun y e => Nat.le_of_not_lt fun l => ?_⟩
  have b := limites e
  obtain ⟨i,j,f⟩ := (corta b.2.2.2 r).mp ((conserva e).mp w)
  exact q y b.2.2.1 l i j f

theorem fuente (f : Fuente n s) (e : M=24*n+16) (p : Certifica M h n a) :
    Menor M s a := by
  have g := (valor f).2
  have v := antes f
  exact minimo p (by omega) (by omega) (DetectorTecho.directa f (by omega)
    (.base (by omega) (by omega)))

theorem decidir (f : Fuente n s) (e : M=24*n+16)
    (p : Menor M s a) (q : Menor M (18*n+13) b) :
    (Cierre n ↔ a=b) ∧ (a≠b → Pierde M (max a b)) := by
  have d : Cierre n ↔ a=b := by
    constructor
    · rintro ⟨u,t,r⟩
      rw [unica t f,← e] at r
      have z := Red.unir (.vuelta p.1) (.unir r q.1)
      exact Nat.le_antisymm (p.2 _ z) (q.2 _ (.vuelta z))
    intro w
    subst b
    subst M
    exact ⟨s,f,.unir p.1 (.vuelta q.1)⟩
  exact ⟨d,fun v => precio f e (fun u => v (d.mp u)) p.1 p.2 q.1 q.2⟩

theorem caida (f : Fuente n s) (e : M=24*n+16) (p : Certifica M h n a)
    (v : ∀ i, i<j → Limpio M (iterar i (18*n+13))) (w : iterar j (18*n+13)<a) :
    Pierde M a := by
  have t := fuente f e p
  have z := p.2.2.1
  have r : Red M (18*n+13) (iterar j (18*n+13)) :=
    (ConexionMarca.conexion (by omega) (by omega)
      (TerminalesHuella.positivo (by omega) _) (by omega)).mpr
      ⟨⟨j,0,rfl⟩,AntesDelEvento.desplazar v⟩
  obtain ⟨b,u,o⟩ := menorDe (by omega : 0<18*n+13) (by omega : 18*n+13≤M)
  have b1 := o _ (.unir (.vuelta u) r)
  have c := (decidir f e t ⟨u,o⟩).2 (by omega)
  rwa [show max a b=a by omega] at c

theorem marca (f : Fuente n s) (e : M=24*n+16) (p : Certifica M h n a)
    (v : Fecha M (18*n+13) k j) (q : Certifica M h k b) :
    (Cierre n ↔ a=b) ∧ (a≠b → Pierde M (max a b)) :=
  decidir f e (fuente f e p) (minimo q (by omega) (by omega) ⟨j,v⟩)

end FlechaLocal
#print axioms FlechaLocal.minimo
#print axioms FlechaLocal.fuente
#print axioms FlechaLocal.decidir
#print axioms FlechaLocal.caida
#print axioms FlechaLocal.marca
